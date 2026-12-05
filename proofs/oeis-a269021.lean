import OMAStatements.S_oeis_a269021
import Mathlib

namespace OMA_A269021

open OMA.S_oeis_a269021 Finset Polynomial

-- ============================================================================
-- Part 1: Young Diagrams, fShape, Up/Down Operators, DU - UD = Id, and R1
-- ============================================================================

def rowLen (lam : List ℕ) (r : ℕ) : ℕ := lam.getD r 0

def IsShape (lam : List ℕ) : Prop :=
  (∀ x ∈ lam, 0 < x) ∧ ∀ r < lam.length, rowLen lam (r + 1) ≤ rowLen lam r

instance : DecidablePred IsShape := fun lam => by
  unfold IsShape; infer_instance

lemma rowLen_eq_getElem {lam : List ℕ} {r : ℕ} (hr : r < lam.length) :
    rowLen lam r = lam[r] := by
  simp [rowLen, List.getD, hr]

lemma rowLen_eq_zero_of_ge {lam : List ℕ} {r : ℕ} (hr : lam.length ≤ r) :
    rowLen lam r = 0 := by
  simp [rowLen, List.getD, show ¬ (r < lam.length) by omega]

lemma isShape_step {lam : List ℕ} (h : IsShape lam) (r : ℕ) :
    rowLen lam (r + 1) ≤ rowLen lam r := by
  by_cases hr : r < lam.length
  · exact h.2 r hr
  · rw [rowLen_eq_zero_of_ge (by omega)]; exact Nat.zero_le _

lemma rowLen_pos_iff {lam : List ℕ} (h : IsShape lam) (r : ℕ) :
    0 < rowLen lam r ↔ r < lam.length := by
  constructor
  · intro hpos
    by_contra hge
    rw [rowLen_eq_zero_of_ge (by omega)] at hpos
    omega
  · intro hlt
    rw [rowLen_eq_getElem hlt]
    exact h.1 lam[r] (List.getElem_mem hlt)

lemma rowLen_antitone {lam : List ℕ} (h : IsShape lam) {i j : ℕ} (hij : i ≤ j) :
    rowLen lam j ≤ rowLen lam i := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst this; exact le_rfl
  | succ j ih =>
    by_cases h' : i ≤ j
    · exact le_trans (isShape_step h j) (ih h')
    · have : i = j + 1 := by omega
      subst this; exact le_rfl

lemma shape_ext {l1 l2 : List ℕ} (h1 : IsShape l1) (h2 : IsShape l2)
    (heq : ∀ r, rowLen l1 r = rowLen l2 r) : l1 = l2 := by
  have hlen : l1.length = l2.length := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpos : 0 < rowLen l2 l1.length := (rowLen_pos_iff h2 _).2 hlt
      rw [← heq l1.length, rowLen_eq_zero_of_ge le_rfl] at hpos
      omega
    · have hpos : 0 < rowLen l1 l2.length := (rowLen_pos_iff h1 _).2 hgt
      rw [heq l2.length, rowLen_eq_zero_of_ge le_rfl] at hpos
      omega
  apply List.ext_getElem hlen
  intro r hr1 hr2
  have := heq r
  rwa [rowLen_eq_getElem hr1, rowLen_eq_getElem hr2] at this

lemma isShape_nil : IsShape [] := by
  constructor
  · intro _ h; cases h
  · intro _ hr; simp at hr

lemma mem_of_mem_set {α : Type*} {l : List α} {i : ℕ} {a x : α} (hx : x ∈ l.set i a) :
    x ∈ l ∨ x = a := by
  induction l generalizing i with
  | nil => simp at hx
  | cons b bs ih =>
    cases i with
    | zero =>
      simp only [List.set_cons_zero, List.mem_cons] at hx
      rcases hx with rfl | hmem
      · exact Or.inr rfl
      · exact Or.inl (List.mem_cons_of_mem _ hmem)
    | succ i' =>
      simp only [List.set_cons_succ, List.mem_cons] at hx
      rcases hx with rfl | hmem
      · exact Or.inl (List.mem_cons_self)
      · rcases ih hmem with h1 | h2
        · exact Or.inl (List.mem_cons_of_mem _ h1)
        · exact Or.inr h2

lemma isShape_cons_iff {k : ℕ} {mu : List ℕ} :
    IsShape (k :: mu) ↔ 0 < k ∧ IsShape mu ∧ rowLen mu 0 ≤ k := by
  constructor
  · intro h
    refine ⟨h.1 k (by simp), ⟨fun x hx => h.1 x (by simp [hx]), fun r _ => ?_⟩, ?_⟩
    · have := isShape_step h (r + 1)
      simpa [rowLen] using this
    · have := isShape_step h 0
      simpa [rowLen] using this
  · rintro ⟨hk, hmu, hle⟩
    refine ⟨fun x hx => ?_, fun r _ => ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hx'
      · exact hk
      · exact hmu.1 x hx'
    · cases r with
      | zero => simpa [rowLen] using hle
      | succ r => simpa [rowLen] using isShape_step hmu r

lemma rowLen_le_sum {lam : List ℕ} (r : ℕ) : rowLen lam r ≤ lam.sum := by
  by_cases hr : r < lam.length
  · rw [rowLen_eq_getElem hr]
    exact List.le_sum_of_mem (List.getElem_mem hr)
  · rw [rowLen_eq_zero_of_ge (by omega)]
    exact Nat.zero_le _

lemma length_le_sum {lam : List ℕ} (h : IsShape lam) : lam.length ≤ lam.sum := by
  induction lam with
  | nil => simp
  | cons a tl ih =>
    have ha := isShape_cons_iff.mp h
    have := ih ha.2.1
    simp only [List.length_cons, List.sum_cons]
    omega

-- Finite set of all shapes of size n
def shapesLe : ℕ → ℕ → Finset (List ℕ)
  | 0, _ => {[]}
  | n + 1, 0 => ∅
  | n + 1, M + 1 =>
    shapesLe (n + 1) M ∪
    (if h : M + 1 ≤ n + 1 then
      (shapesLe (n + 1 - (M + 1)) (M + 1)).image (fun lam => (M + 1) :: lam)
    else ∅)

lemma mem_shapesLe : ∀ (n M : ℕ) (lam : List ℕ),
    lam ∈ shapesLe n M ↔ IsShape lam ∧ lam.sum = n ∧ ∀ x ∈ lam, x ≤ M := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero =>
      intro M lam
      simp only [shapesLe, mem_singleton]
      constructor
      · rintro rfl
        exact ⟨isShape_nil, rfl, fun _ h => by cases h⟩
      · rintro ⟨hsh, hsum, _⟩
        cases lam with
        | nil => rfl
        | cons a tl =>
          have ha := (isShape_cons_iff.mp hsh).1
          simp only [List.sum_cons] at hsum
          omega
    | succ n =>
      intro M
      induction M with
      | zero =>
        intro lam
        simp only [shapesLe, notMem_empty, false_iff]
        rintro ⟨hsh, hsum, hle⟩
        cases lam with
        | nil => simp at hsum
        | cons a tl =>
          have ha := (isShape_cons_iff.mp hsh).1
          have hale := hle a (by simp)
          omega
      | succ M ihM =>
        intro lam
        simp only [shapesLe, mem_union]
        constructor
        · rintro (h1 | h2)
          · obtain ⟨hsh, hsum, hle⟩ := (ihM lam).1 h1
            exact ⟨hsh, hsum, fun x hx => le_trans (hle x hx) (Nat.le_succ M)⟩
          · split_ifs at h2 with hleM
            · rw [mem_image] at h2
              rcases h2 with ⟨tl, htl, rfl⟩
              have hlt : n + 1 - (M + 1) < n + 1 := by omega
              obtain ⟨hsh, hsum, hle⟩ := (ih _ hlt (M + 1) tl).1 htl
              have hrl : rowLen tl 0 ≤ M + 1 := by
                by_cases hne : 0 < tl.length
                · rw [rowLen_eq_getElem hne]; exact hle _ (List.getElem_mem hne)
                · rw [rowLen_eq_zero_of_ge (by omega)]; omega
              refine ⟨isShape_cons_iff.2 ⟨by omega, hsh, hrl⟩, ?_, ?_⟩
              · simp only [List.sum_cons]; omega
              · intro x hx
                rcases List.mem_cons.mp hx with rfl | hx'
                · exact le_rfl
                · exact hle x hx'
            · simp at h2
        · rintro ⟨hsh, hsum, hle⟩
          cases lam with
          | nil => simp at hsum
          | cons a tl =>
            have ha := isShape_cons_iff.mp hsh
            have hale : a ≤ M + 1 := hle a (by simp)
            by_cases haeq : a = M + 1
            · subst haeq
              right
              have hleM : M + 1 ≤ n + 1 := by
                simp only [List.sum_cons] at hsum; omega
              simp only [hleM, ↓reduceDIte, mem_image]
              refine ⟨tl, ?_, rfl⟩
              have hlt : n + 1 - (M + 1) < n + 1 := by omega
              rw [ih _ hlt (M + 1) tl]
              refine ⟨ha.2.1, ?_, fun x hx => hle x (by simp [hx])⟩
              simp only [List.sum_cons] at hsum; omega
            · left
              rw [ihM]
              refine ⟨hsh, hsum, fun x hx => ?_⟩
              rcases List.mem_cons.mp hx with rfl | hx'
              · omega
              · have hxa : x ≤ a := by
                  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx'
                  have := rowLen_antitone ha.2.1 (Nat.zero_le j)
                  rw [rowLen_eq_getElem hj] at this
                  exact le_trans this ha.2.2
                omega

def Part (n : ℕ) : Finset (List ℕ) := shapesLe n n

lemma mem_Part {n : ℕ} {lam : List ℕ} :
    lam ∈ Part n ↔ IsShape lam ∧ lam.sum = n := by
  unfold Part
  rw [mem_shapesLe]
  constructor
  · rintro ⟨h1, h2, _⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, h2, fun x hx => ?_⟩
    rw [← h2]; exact List.le_sum_of_mem hx

-- Addable / removable rows and box operations
def addable (lam : List ℕ) (r : ℕ) : Prop :=
  r ≤ lam.length ∧ (r = 0 ∨ rowLen lam r < rowLen lam (r - 1))

def removable (lam : List ℕ) (r : ℕ) : Prop :=
  r < lam.length ∧ rowLen lam (r + 1) < rowLen lam r

instance (lam : List ℕ) : DecidablePred (addable lam) := fun r => by
  unfold addable; infer_instance

instance (lam : List ℕ) : DecidablePred (removable lam) := fun r => by
  unfold removable; infer_instance

def addBox (lam : List ℕ) (r : ℕ) : List ℕ :=
  if r < lam.length then lam.set r (lam.getD r 0 + 1)
  else if r = lam.length then lam ++ [1]
  else lam

def remBox (lam : List ℕ) (r : ℕ) : List ℕ :=
  if r < lam.length then
    if lam.getD r 0 ≤ 1 then lam.eraseIdx r
    else lam.set r (lam.getD r 0 - 1)
  else lam

lemma rowLen_addBox {lam : List ℕ} {r : ℕ} (h : IsShape lam) (hadd : addable lam r) (j : ℕ) :
    rowLen (addBox lam r) j = if j = r then rowLen lam r + 1 else rowLen lam j := by
  unfold addBox
  by_cases hlt : r < lam.length
  · simp only [hlt, ↓reduceIte]
    by_cases hj : j < lam.length
    · rw [rowLen_eq_getElem (by simp [hj]), List.getElem_set]
      by_cases hjeq : r = j
      · subst hjeq; simp [rowLen, List.getD, hlt]
      · simp [hjeq, Ne.symm hjeq, rowLen_eq_getElem hj]
    · have hjne : j ≠ r := by omega
      rw [rowLen_eq_zero_of_ge (by simp; omega), if_neg hjne, rowLen_eq_zero_of_ge (by omega)]
  · have hreq : r = lam.length := by have := hadd.1; omega
    subst hreq
    simp only [lt_irrefl, ↓reduceIte]
    by_cases hj : j < lam.length
    · have hjne : j ≠ lam.length := by omega
      rw [rowLen_eq_getElem (by simp; omega), List.getElem_append_left hj, if_neg hjne,
          rowLen_eq_getElem hj]
    · by_cases hjeq : j = lam.length
      · subst hjeq
        rw [rowLen_eq_getElem (by simp), List.getElem_append_right le_rfl]
        simp [rowLen_eq_zero_of_ge le_rfl]
      · rw [rowLen_eq_zero_of_ge (by simp; omega), if_neg hjeq, rowLen_eq_zero_of_ge (by omega)]

lemma isShape_addBox {lam : List ℕ} {r : ℕ} (h : IsShape lam) (hadd : addable lam r) :
    IsShape (addBox lam r) := by
  constructor
  · intro x hx
    unfold addBox at hx
    split_ifs at hx with hlt hreq
    · rcases mem_of_mem_set hx with hx' | rfl
      · exact h.1 x hx'
      · omega
    · rcases List.mem_append.mp hx with hx' | hx'
      · exact h.1 x hx'
      · simp at hx'; omega
    · exact h.1 x hx
  · intro j _
    rw [rowLen_addBox h hadd (j + 1), rowLen_addBox h hadd j]
    by_cases h1 : j + 1 = r
    · simp only [h1, ↓reduceIte, show ¬ (j = r) by omega]
      have hj : r = j + 1 := h1.symm
      subst hj
      rcases hadd.2 with h0 | hlt
      · omega
      · simpa using hlt
    · by_cases h2 : j = r
      · subst h2
        simp only [show ¬ (j + 1 = j) by omega, ↓reduceIte]
        have := isShape_step h j; omega
      · simp only [h1, h2, ↓reduceIte]
        exact isShape_step h j

lemma sum_addBox {lam : List ℕ} {r : ℕ} (h : IsShape lam) (hadd : addable lam r) :
    (addBox lam r).sum = lam.sum + 1 := by
  unfold addBox
  split_ifs with hlt hreq
  · have hset : ∀ (l : List ℕ) (i : ℕ) (v : ℕ) (hi : i < l.length),
        (l.set i v).sum + l[i]'hi = l.sum + v := by
      intro l
      induction l with
      | nil => intro i _ hi; simp at hi
      | cons a tl ih =>
        intro i v hi
        cases i with
        | zero => simp; omega
        | succ i =>
          simp only [List.set_cons_succ, List.sum_cons, List.getElem_cons_succ]
          have := ih i v (by simp at hi; omega)
          omega
    have h1 := hset lam r (lam.getD r 0 + 1) hlt
    have h2 : lam.getD r 0 = lam[r]'hlt := by simp [List.getD, hlt]
    omega
  · simp
  · have := hadd.1; omega

lemma rowLen_remBox {lam : List ℕ} {r : ℕ} (h : IsShape lam) (hrem : removable lam r) (j : ℕ) :
    rowLen (remBox lam r) j = if j = r then rowLen lam r - 1 else rowLen lam j := by
  unfold remBox
  have hlt := hrem.1
  simp only [hlt, ↓reduceIte]
  have hpos : 0 < lam.getD r 0 := by
    have := (rowLen_pos_iff h r).2 hlt; exact this
  by_cases hle1 : lam.getD r 0 ≤ 1
  · simp only [hle1, ↓reduceIte]
    have hval1 : rowLen lam r = 1 := by unfold rowLen; omega
    have hnext0 : rowLen lam (r + 1) = 0 := by have := hrem.2; omega
    have hlast : r + 1 = lam.length := by
      by_contra hne
      have : 0 < rowLen lam (r + 1) := (rowLen_pos_iff h _).2 (by omega)
      omega
    by_cases hj : j < r
    · have hjne : j ≠ r := by omega
      have hlen_er : j < (lam.eraseIdx r).length := by simp [List.length_eraseIdx, hlt]; omega
      rw [rowLen_eq_getElem hlen_er,
          List.getElem_eraseIdx_of_lt (h := hlen_er) hj, if_neg hjne, rowLen_eq_getElem (by omega)]
    · by_cases hjeq : j = r
      · subst hjeq
        rw [rowLen_eq_zero_of_ge (by simp [List.length_eraseIdx, hlt]; omega), if_pos rfl, hval1]
      · rw [rowLen_eq_zero_of_ge (by simp [List.length_eraseIdx, hlt]; omega), if_neg hjeq,
            rowLen_eq_zero_of_ge (by omega)]
  · simp only [hle1, ↓reduceIte]
    by_cases hj : j < lam.length
    · rw [rowLen_eq_getElem (by simp [hj]), List.getElem_set]
      by_cases hjeq : r = j
      · subst hjeq; simp [rowLen, List.getD, hlt]
      · simp [hjeq, Ne.symm hjeq, rowLen_eq_getElem hj]
    · have hjne : j ≠ r := by omega
      rw [rowLen_eq_zero_of_ge (by simp; omega), if_neg hjne, rowLen_eq_zero_of_ge (by omega)]

lemma isShape_remBox {lam : List ℕ} {r : ℕ} (h : IsShape lam) (hrem : removable lam r) :
    IsShape (remBox lam r) := by
  constructor
  · intro x hx
    unfold remBox at hx
    simp only [hrem.1, ↓reduceIte] at hx
    split_ifs at hx with hle1
    · exact h.1 x (List.mem_of_mem_eraseIdx hx)
    · rcases mem_of_mem_set hx with hx' | rfl
      · exact h.1 x hx'
      · omega
  · intro j _
    rw [rowLen_remBox h hrem (j + 1), rowLen_remBox h hrem j]
    by_cases h1 : j + 1 = r
    · simp only [h1, ↓reduceIte, show ¬ (j = r) by omega]
      rw [← h1]
      have := isShape_step h j; omega
    · by_cases h2 : j = r
      · subst h2
        simp only [show ¬ (j + 1 = j) by omega, ↓reduceIte]
        have := hrem.2; omega
      · simp only [h1, h2, ↓reduceIte]
        exact isShape_step h j

lemma sum_remBox {lam : List ℕ} {r : ℕ} (h : IsShape lam) (hrem : removable lam r) :
    (remBox lam r).sum + 1 = lam.sum := by
  unfold remBox
  have hlt := hrem.1
  simp only [hlt, ↓reduceIte]
  have hpos : 0 < lam.getD r 0 := (rowLen_pos_iff h r).2 hlt
  by_cases hle1 : lam.getD r 0 ≤ 1
  · simp only [hle1, ↓reduceIte]
    have herase : ∀ (l : List ℕ) (i : ℕ) (hi : i < l.length), (l.eraseIdx i).sum + l[i]'hi = l.sum := by
      intro l
      induction l with
      | nil => intro i hi; simp at hi
      | cons a tl ih =>
        intro i hi
        cases i with
        | zero => simp; omega
        | succ i =>
          simp only [List.eraseIdx_cons_succ, List.sum_cons, List.getElem_cons_succ]
          have := ih i (by simp at hi; omega)
          omega
    have h1 := herase lam r hlt
    have h2 : lam[r]'hlt = 1 := by
      have : lam.getD r 0 = lam[r]'hlt := by simp [List.getD, hlt]
      omega
    omega
  · simp only [hle1, ↓reduceIte]
    have hset : ∀ (l : List ℕ) (i : ℕ) (v : ℕ) (hi : i < l.length),
        (l.set i v).sum + l[i]'hi = l.sum + v := by
      intro l
      induction l with
      | nil => intro i _ hi; simp at hi
      | cons a tl ih =>
        intro i v hi
        cases i with
        | zero => simp; omega
        | succ i =>
          simp only [List.set_cons_succ, List.sum_cons, List.getElem_cons_succ]
          have := ih i v (by simp at hi; omega)
          omega
    have h1 := hset lam r (lam.getD r 0 - 1) hlt
    have h2 : lam.getD r 0 = lam[r]'hlt := by simp [List.getD, hlt]
    omega

lemma removable_addBox_self {lam : List ℕ} {r : ℕ} (h : IsShape lam) (hadd : addable lam r) :
    removable (addBox lam r) r := by
  have hsh := isShape_addBox h hadd
  refine ⟨(rowLen_pos_iff hsh r).1 ?_, ?_⟩
  · rw [rowLen_addBox h hadd r]; simp
  · rw [rowLen_addBox h hadd (r + 1), rowLen_addBox h hadd r]
    simp only [Nat.add_eq_left, one_ne_zero, ↓reduceIte]
    have := isShape_step h r; omega

lemma addable_remBox_self {lam : List ℕ} {r : ℕ} (h : IsShape lam) (hrem : removable lam r) :
    addable (remBox lam r) r := by
  have hsh := isShape_remBox h hrem
  refine ⟨?_, ?_⟩
  · by_cases h1 : rowLen lam r = 1
    · have hnext0 : rowLen lam (r + 1) = 0 := by have := hrem.2; omega
      have hlen : (remBox lam r).length = r := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hpos : 0 < rowLen lam (remBox lam r).length := (rowLen_pos_iff h _).2 (by have := hrem.1; omega)
          have h0 : rowLen (remBox lam r) (remBox lam r).length = 0 := rowLen_eq_zero_of_ge le_rfl
          rw [rowLen_remBox h hrem] at h0
          simp only [show (remBox lam r).length ≠ r by omega, ↓reduceIte] at h0
          omega
        · have hpos : 0 < rowLen (remBox lam r) r := (rowLen_pos_iff hsh _).2 hgt
          rw [rowLen_remBox h hrem] at hpos; simp [h1] at hpos
      omega
    · have hpos : 0 < rowLen (remBox lam r) r := by
        rw [rowLen_remBox h hrem]; simp only [↓reduceIte]
        have := (rowLen_pos_iff h r).2 hrem.1; omega
      exact le_of_lt ((rowLen_pos_iff hsh r).1 hpos)
  · by_cases hr0 : r = 0
    · exact Or.inl hr0
    · right
      rw [rowLen_remBox h hrem r, rowLen_remBox h hrem (r - 1)]
      simp only [↓reduceIte, show r - 1 ≠ r by omega]
      have hpos : 0 < rowLen lam r := (rowLen_pos_iff h r).2 hrem.1
      have hle : rowLen lam r ≤ rowLen lam (r - 1) := by
        have := isShape_step h (r - 1); rwa [Nat.sub_add_cancel (by omega)] at this
      omega

lemma remBox_addBox {lam : List ℕ} {r : ℕ} (h : IsShape lam) (hadd : addable lam r) :
    remBox (addBox lam r) r = lam := by
  have hsh := isShape_addBox h hadd
  have hrem := removable_addBox_self h hadd
  apply shape_ext (isShape_remBox hsh hrem) h
  intro j
  rw [rowLen_remBox hsh hrem j, rowLen_addBox h hadd j]
  split_ifs with hj
  · subst hj; rw [rowLen_addBox h hadd j]; simp
  · rfl

lemma addBox_remBox {lam : List ℕ} {r : ℕ} (h : IsShape lam) (hrem : removable lam r) :
    addBox (remBox lam r) r = lam := by
  have hsh := isShape_remBox h hrem
  have hadd := addable_remBox_self h hrem
  apply shape_ext (isShape_addBox hsh hadd) h
  intro j
  rw [rowLen_addBox hsh hadd j, rowLen_remBox h hrem j]
  split_ifs with hj
  · subst hj
    rw [rowLen_remBox h hrem j]; simp only [↓reduceIte]
    have := (rowLen_pos_iff h j).2 hrem.1; omega
  · rfl

lemma card_addable_eq_card_removable_add_one {lam : List ℕ} (h : IsShape lam) :
    ((Finset.range (lam.length + 1)).filter (addable lam)).card =
    ((Finset.range lam.length).filter (removable lam)).card + 1 := by
  have hsplit : (Finset.range (lam.length + 1)).filter (addable lam) =
      insert 0 (((Finset.range lam.length).filter (removable lam)).image (· + 1)) := by
    ext r
    simp only [mem_filter, mem_range, mem_insert, mem_image]
    constructor
    · rintro ⟨hr, hadd⟩
      cases r with
      | zero => exact Or.inl rfl
      | succ r =>
        right
        refine ⟨r, ⟨by omega, by omega, ?_⟩, rfl⟩
        rcases hadd.2 with h0 | hlt
        · omega
        · simpa using hlt
    · rintro (rfl | ⟨r', ⟨hr', hrem⟩, rfl⟩)
      · exact ⟨by omega, Nat.zero_le _, Or.inl rfl⟩
      · exact ⟨by omega, by omega, Or.inr (by simpa using hrem.2)⟩
  rw [hsplit, card_insert_of_notMem, card_image_of_injective _ Nat.succ_injective]
  simp

lemma addable_remBox_iff_removable_addBox {lam : List ℕ} (h : IsShape lam)
    {r1 r2 : ℕ} (hne : r1 ≠ r2) :
    (addable lam r1 ∧ removable (addBox lam r1) r2) ↔
    (removable lam r2 ∧ addable (remBox lam r2) r1) := by
  constructor
  · rintro ⟨hadd1, hrem2⟩
    have hsh1 := isShape_addBox h hadd1
    have hlt2 : rowLen (addBox lam r1) (r2 + 1) < rowLen (addBox lam r1) r2 := hrem2.2
    rw [rowLen_addBox h hadd1 (r2 + 1), rowLen_addBox h hadd1 r2] at hlt2
    simp only [if_neg hne.symm] at hlt2
    have hrem2_orig : removable lam r2 := by
      refine ⟨(rowLen_pos_iff h r2).1 ?_, ?_⟩
      · split_ifs at hlt2 <;> omega
      · split_ifs at hlt2 with h1
        · rw [← h1] at hlt2; omega
        · omega
    refine ⟨hrem2_orig, ?_, ?_⟩
    · have hsh2 := isShape_remBox h hrem2_orig
      by_cases hr1_lt : r1 < (remBox lam r2).length
      · omega
      · -- r1 >= (remBox lam r2).length, show r1 = (remBox lam r2).length
        by_cases hpos : 0 < rowLen lam r1
        · have : 0 < rowLen (remBox lam r2) r1 := by
            rw [rowLen_remBox h hrem2_orig r1]; simp [hne, hpos]
          have := (rowLen_pos_iff hsh2 r1).1 this; omega
        · have hr1_eq : r1 = lam.length := by
            have hle := hadd1.1
            by_contra hne'
            have := (rowLen_pos_iff h r1).2 (by omega); omega
          subst hr1_eq
          by_cases hlen0 : lam.length = 0
          · simp [hlen0]
          · have hpos_prev : 0 < rowLen (remBox lam r2) (lam.length - 1) := by
              rw [rowLen_remBox h hrem2_orig (lam.length - 1)]
              split_ifs with heq
              · have h1 : r2 + 1 = lam.length := by omega
                simp only [h1, ↓reduceIte] at hlt2
                omega
              · exact (rowLen_pos_iff h _).2 (by omega)
            have := (rowLen_pos_iff hsh2 (lam.length - 1)).1 hpos_prev; omega
    · by_cases hr10 : r1 = 0
      · exact Or.inl hr10
      · right
        rw [rowLen_remBox h hrem2_orig r1, rowLen_remBox h hrem2_orig (r1 - 1)]
        simp only [if_neg hne]
        split_ifs with heq
        · have hr1_eq : r1 = r2 + 1 := by omega
          simp only [hr1_eq, ↓reduceIte] at hlt2
          have : rowLen lam r1 = rowLen lam (r2 + 1) := by rw [hr1_eq]
          omega
        · rcases hadd1.2 with h0 | hlt1
          · omega
          · exact hlt1
  · rintro ⟨hrem2, hadd1⟩
    have hsh2 := isShape_remBox h hrem2
    have hadd1_orig : addable lam r1 := by
      refine ⟨?_, ?_⟩
      · have hlen_le : (remBox lam r2).length ≤ lam.length := by
          by_contra hgt
          have hpos := (rowLen_pos_iff hsh2 lam.length).2 (by omega)
          rw [rowLen_remBox h hrem2 lam.length] at hpos
          split_ifs at hpos with heq
          · have := hrem2.1; omega
          · rw [rowLen_eq_zero_of_ge le_rfl] at hpos; omega
        exact le_trans hadd1.1 hlen_le
      · rcases hadd1.2 with hr10 | hlt1
        · exact Or.inl hr10
        · right
          rw [rowLen_remBox h hrem2 r1, rowLen_remBox h hrem2 (r1 - 1)] at hlt1
          simp only [if_neg hne] at hlt1
          split_ifs at hlt1 with h1
          · rw [h1]; omega
          · omega
    have hsh1 := isShape_addBox h hadd1_orig
    refine ⟨hadd1_orig, ?_, ?_⟩
    · refine (rowLen_pos_iff hsh1 r2).1 ?_
      rw [rowLen_addBox h hadd1_orig r2, if_neg hne.symm]
      exact (rowLen_pos_iff h r2).2 hrem2.1
    · rw [rowLen_addBox h hadd1_orig (r2 + 1), rowLen_addBox h hadd1_orig r2, if_neg hne.symm]
      split_ifs with heq
      · have hr1_pos : r1 ≠ 0 := by omega
        rcases hadd1.2 with h0 | hlt1
        · omega
        · rw [rowLen_remBox h hrem2 r1, rowLen_remBox h hrem2 (r1 - 1)] at hlt1
          simp only [if_neg hne, show r1 - 1 = r2 by omega, ↓reduceIte] at hlt1
          have hpos2 : 0 < rowLen lam r2 := (rowLen_pos_iff h r2).2 hrem2.1
          have : rowLen lam (r2 + 1) = rowLen lam r1 := by rw [heq]
          omega
      · exact hrem2.2

lemma remBox_addBox_comm {lam : List ℕ} (h : IsShape lam) {r1 r2 : ℕ} (hne : r1 ≠ r2)
    (hadd1 : addable lam r1) (hrem2 : removable (addBox lam r1) r2) :
    remBox (addBox lam r1) r2 = addBox (remBox lam r2) r1 := by
  have hpair := (addable_remBox_iff_removable_addBox h hne).1 ⟨hadd1, hrem2⟩
  have hsh1 := isShape_addBox h hadd1
  have hsh2 := isShape_remBox h hpair.1
  apply shape_ext (isShape_remBox hsh1 hrem2) (isShape_addBox hsh2 hpair.2)
  intro j
  rw [rowLen_remBox hsh1 hrem2 j, rowLen_addBox h hadd1 j,
      rowLen_addBox hsh2 hpair.2 j, rowLen_remBox h hpair.1 j]
  by_cases hj1 : j = r1
  · subst hj1
    simp only [if_neg hne, if_pos rfl]
    rw [rowLen_remBox h hpair.1 j, if_neg hne]
  · by_cases hj2 : j = r2
    · subst hj2
      simp only [if_pos rfl, if_neg hj1]
      rw [rowLen_addBox h hadd1 j, if_neg hj1]
    · simp only [if_neg hj1, if_neg hj2]

-- fShape and U, D operators
def fShape : ℕ → List ℕ → ℕ
  | 0, lam => if lam = [] then 1 else 0
  | n + 1, lam =>
    if IsShape lam ∧ lam.sum = n + 1 then
      ∑ r ∈ (Finset.range lam.length).filter (removable lam), fShape n (remBox lam r)
    else 0

lemma fShape_eq_zero_of_not_mem {n : ℕ} {lam : List ℕ} (h : ¬ (IsShape lam ∧ lam.sum = n)) :
    fShape n lam = 0 := by
  cases n with
  | zero =>
    unfold fShape
    split_ifs with hnil
    · subst hnil; exfalso; exact h ⟨isShape_nil, rfl⟩
    · rfl
  | succ n =>
    unfold fShape
    rw [if_neg h]

def U (v : List ℕ → ℚ) (lam : List ℕ) : ℚ :=
  if IsShape lam then
    ∑ r ∈ (Finset.range lam.length).filter (removable lam), v (remBox lam r)
  else 0

def D (v : List ℕ → ℚ) (lam : List ℕ) : ℚ :=
  if IsShape lam then
    ∑ r ∈ (Finset.range (lam.length + 1)).filter (addable lam), v (addBox lam r)
  else 0

def fVec (n : ℕ) (lam : List ℕ) : ℚ := (fShape n lam : ℚ)

lemma U_fVec (n : ℕ) (lam : List ℕ) : U (fVec n) lam = fVec (n + 1) lam := by
  unfold U fVec
  conv_rhs => unfold fShape
  by_cases hsh : IsShape lam
  · simp only [hsh, ↓reduceIte, true_and]
    by_cases hsum : lam.sum = n + 1
    · simp only [hsum, ↓reduceIte, Nat.cast_sum]
    · simp only [hsum, ↓reduceIte, Nat.cast_zero]
      apply Finset.sum_eq_zero
      intro r hr
      rw [mem_filter] at hr
      have hsr := sum_remBox hsh hr.2
      rw [fShape_eq_zero_of_not_mem (fun h => by omega)]
      rfl
  · simp [hsh]

lemma DU_sub_UD (v : List ℕ → ℚ) {lam : List ℕ} (h : IsShape lam) :
    D (U v) lam - U (D v) lam = v lam := by
  unfold D U
  simp only [h, ↓reduceIte]
  -- Expand D (U v) lam
  have hDU : ∑ r1 ∈ (Finset.range (lam.length + 1)).filter (addable lam),
        (if IsShape (addBox lam r1) then
          ∑ r2 ∈ (Finset.range (addBox lam r1).length).filter (removable (addBox lam r1)),
            v (remBox (addBox lam r1) r2)
        else 0) =
      ((Finset.range (lam.length + 1)).filter (addable lam)).card * v lam +
      ∑ p ∈ (((Finset.range (lam.length + 1)).filter (addable lam)).sigma fun r1 =>
        ((Finset.range (addBox lam r1).length).filter (removable (addBox lam r1))).erase r1),
        v (remBox (addBox lam p.1) p.2) := by
    rw [Finset.sum_sigma, ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r1 hr1
    rw [mem_filter] at hr1
    have hsh1 := isShape_addBox h hr1.2
    have hrem1 := removable_addBox_self h hr1.2
    simp only [hsh1, ↓reduceIte]
    have hmem : r1 ∈ (Finset.range (addBox lam r1).length).filter (removable (addBox lam r1)) := by
      rw [mem_filter, mem_range]; exact ⟨hrem1.1, hrem1⟩
    rw [← Finset.add_sum_erase _ _ hmem, remBox_addBox h hr1.2]
  -- Expand U (D v) lam
  have hUD : ∑ r2 ∈ (Finset.range lam.length).filter (removable lam),
        (if IsShape (remBox lam r2) then
          ∑ r1 ∈ (Finset.range ((remBox lam r2).length + 1)).filter (addable (remBox lam r2)),
            v (addBox (remBox lam r2) r1)
        else 0) =
      ((Finset.range lam.length).filter (removable lam)).card * v lam +
      ∑ p ∈ (((Finset.range lam.length).filter (removable lam)).sigma fun r2 =>
        ((Finset.range ((remBox lam r2).length + 1)).filter (addable (remBox lam r2))).erase r2),
        v (addBox (remBox lam p.1) p.2) := by
    rw [Finset.sum_sigma, ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r2 hr2
    rw [mem_filter] at hr2
    have hsh2 := isShape_remBox h hr2.2
    have hadd2 := addable_remBox_self h hr2.2
    simp only [hsh2, ↓reduceIte]
    have hmem : r2 ∈ (Finset.range ((remBox lam r2).length + 1)).filter (addable (remBox lam r2)) := by
      rw [mem_filter, mem_range]; exact ⟨Nat.lt_succ_of_le hadd2.1, hadd2⟩
    rw [← Finset.add_sum_erase _ _ hmem, addBox_remBox h hr2.2]
  rw [hDU, hUD]
  -- Off-diagonal sums are equal by swapping (r1, r2) <-> (r2, r1)
  have hoff :
      ∑ p ∈ (((Finset.range (lam.length + 1)).filter (addable lam)).sigma fun r1 =>
        ((Finset.range (addBox lam r1).length).filter (removable (addBox lam r1))).erase r1),
        v (remBox (addBox lam p.1) p.2) =
      ∑ p ∈ (((Finset.range lam.length).filter (removable lam)).sigma fun r2 =>
        ((Finset.range ((remBox lam r2).length + 1)).filter (addable (remBox lam r2))).erase r2),
        v (addBox (remBox lam p.1) p.2) := by
    apply Finset.sum_nbij (fun p => ⟨p.2, p.1⟩)
    · intro p hp
      simp only [mem_sigma, mem_filter, mem_range, mem_erase] at hp ⊢
      obtain ⟨⟨_, hadd1⟩, hne, _, hrem2⟩ := hp
      have hpair := (addable_remBox_iff_removable_addBox h (Ne.symm hne)).1 ⟨hadd1, hrem2⟩
      exact ⟨⟨hpair.1.1, hpair.1⟩, Ne.symm hne, Nat.lt_succ_of_le hpair.2.1, hpair.2⟩
    · intro p1 _ p2 _ heq
      cases p1; cases p2; simp at heq; rcases heq with ⟨rfl, rfl⟩; rfl
    · intro q hq
      simp only [mem_coe, Set.mem_image, mem_sigma, mem_filter, mem_range, mem_erase] at hq ⊢
      obtain ⟨⟨_, hrem2⟩, hne, _, hadd1⟩ := hq
      have hpair := (addable_remBox_iff_removable_addBox h hne).2 ⟨hrem2, hadd1⟩
      exact ⟨⟨q.2, q.1⟩, ⟨⟨Nat.lt_succ_of_le hpair.1.1, hpair.1⟩, Ne.symm hne, hpair.2.1, hpair.2⟩, rfl⟩
    · intro p hp
      simp only [mem_sigma, mem_filter, mem_erase] at hp
      exact congrArg v (remBox_addBox_comm h (Ne.symm hp.2.1) hp.1.2 hp.2.2.2)
  rw [hoff, card_addable_eq_card_removable_add_one h]
  push_cast
  ring

lemma D_fVec (n : ℕ) {lam : List ℕ} (h : IsShape lam) :
    D (fVec (n + 1)) lam = ((n + 1 : ℕ) : ℚ) * fVec n lam := by
  induction n generalizing lam with
  | zero =>
    have h0 : D (U (fVec 0)) lam - U (D (fVec 0)) lam = fVec 0 lam := DU_sub_UD (fVec 0) h
    have hD0 : ∀ mu, D (fVec 0) mu = 0 := by
      intro mu
      unfold D
      split_ifs with hmu
      · apply Finset.sum_eq_zero
        intro r hr
        rw [mem_filter] at hr
        have hsum := sum_addBox hmu hr.2
        unfold fVec
        rw [fShape_eq_zero_of_not_mem (fun hc => by omega)]
        rfl
      · rfl
    have hUD0 : U (D (fVec 0)) lam = 0 := by
      unfold U; simp [hD0]
    have hU0 : U (fVec 0) = fVec 1 := funext (U_fVec 0)
    rw [hU0] at h0
    have hEq : D (fVec 1) lam = fVec 0 lam := by linarith
    simpa using hEq
  | succ n ih =>
    have h1 : D (U (fVec (n + 1))) lam - U (D (fVec (n + 1))) lam = fVec (n + 1) lam :=
      DU_sub_UD (fVec (n + 1)) h
    have hUD : U (D (fVec (n + 1))) lam = ((n + 1 : ℕ) : ℚ) * U (fVec n) lam := by
      unfold U
      simp only [h, ↓reduceIte, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r hr
      rw [mem_filter] at hr
      exact ih (isShape_remBox h hr.2)
    have hU1 : U (fVec (n + 1)) = fVec (n + 2) := funext (U_fVec (n + 1))
    have hU0 : U (fVec n) lam = fVec (n + 1) lam := U_fVec n lam
    rw [hU1, hUD, hU0] at h1
    push_cast at h1 ⊢
    linarith

-- Inner product adjointness between U and D on Part n
lemma inner_U_eq_inner_D (n : ℕ) (v w : List ℕ → ℚ) :
    ∑ lam ∈ Part (n + 1), U v lam * w lam = ∑ mu ∈ Part n, v mu * D w mu := by
  have hL : ∑ lam ∈ Part (n + 1), U v lam * w lam =
      ∑ p ∈ ((Part (n + 1)).sigma fun lam => (Finset.range lam.length).filter (removable lam)),
        v (remBox p.1 p.2) * w p.1 := by
    rw [Finset.sum_sigma]
    apply Finset.sum_congr rfl
    intro lam hlam
    have hsh := (mem_Part.1 hlam).1
    simp only [U, hsh, ↓reduceIte, Finset.sum_mul]
  have hR : ∑ mu ∈ Part n, v mu * D w mu =
      ∑ q ∈ ((Part n).sigma fun mu => (Finset.range (mu.length + 1)).filter (addable mu)),
        v q.1 * w (addBox q.1 q.2) := by
    rw [Finset.sum_sigma]
    apply Finset.sum_congr rfl
    intro mu hmu
    have hsh := (mem_Part.1 hmu).1
    simp only [D, hsh, ↓reduceIte, Finset.mul_sum]
  rw [hL, hR]
  apply Finset.sum_nbij (fun p => ⟨remBox p.1 p.2, p.2⟩)
  · intro p hp
    simp only [mem_sigma, mem_Part, mem_filter, mem_range] at hp ⊢
    obtain ⟨⟨hsh, hsum⟩, _, hrem⟩ := hp
    have hadd := addable_remBox_self hsh hrem
    exact ⟨⟨isShape_remBox hsh hrem, by have := sum_remBox hsh hrem; omega⟩,
           Nat.lt_succ_of_le hadd.1, hadd⟩
  · intro p1 hp1 p2 hp2 heq
    simp only [mem_coe, mem_sigma, mem_Part, mem_filter, mem_range] at hp1 hp2
    have h2 : p1.2 = p2.2 := by
      have := congrArg Sigma.snd heq; exact this
    have h1 : remBox p1.1 p1.2 = remBox p2.1 p2.2 := by
      have := congrArg Sigma.fst heq; exact this
    have h1' : p1.1 = p2.1 := by
      rw [← addBox_remBox hp1.1.1 hp1.2.2, ← addBox_remBox hp2.1.1 hp2.2.2, h1, h2]
    cases p1; cases p2; simp only at h1' h2; subst h1'; subst h2; rfl
  · intro q hq
    simp only [mem_coe, Set.mem_image, mem_sigma, mem_Part, mem_filter, mem_range] at hq ⊢
    obtain ⟨⟨hsh, hsum⟩, _, hadd⟩ := hq
    have hrem := removable_addBox_self hsh hadd
    refine ⟨⟨addBox q.1 q.2, q.2⟩,
      ⟨⟨isShape_addBox hsh hadd, by dsimp only; have := sum_addBox hsh hadd; omega⟩, hrem.1, hrem⟩, ?_⟩
    exact Sigma.ext (remBox_addBox hsh hadd) (by simp)
  · intro p hp
    simp only [mem_sigma, mem_Part, mem_filter] at hp
    rw [addBox_remBox hp.1.1 hp.2.2]

-- Restricting to first row length k (aShape n k) and proving R1 for 2k >= n + 1
def aShape (n k : ℕ) : ℕ :=
  ∑ lam ∈ (Part n).filter (fun lam => rowLen lam 0 = k), (fShape n lam)^2

def fRow (n k : ℕ) (mu : List ℕ) : ℚ :=
  if IsShape mu ∧ mu.sum + k = n ∧ rowLen mu 0 ≤ k then
    if k = 0 then fVec n mu else fVec n (k :: mu)
  else 0

lemma aShape_eq_sum_fRow {n k : ℕ} (hk : 1 ≤ k) :
    (aShape n k : ℚ) = ∑ mu ∈ Part (n - k), (fRow n k mu)^2 := by
  by_cases hle : k ≤ n
  · unfold aShape
    rw [Nat.cast_sum]
    have hsub : ∑ mu ∈ (Part (n - k)).filter (fun mu => rowLen mu 0 ≤ k), (fRow n k mu)^2 =
        ∑ mu ∈ Part (n - k), (fRow n k mu)^2 := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro mu hmu hnot
      have hgt : ¬ (rowLen mu 0 ≤ k) := fun h => hnot (mem_filter.2 ⟨hmu, h⟩)
      simp [fRow, hgt]
    rw [← hsub]
    symm
    apply Finset.sum_nbij (fun mu => k :: mu)
    · intro mu hmu
      rw [mem_filter, mem_Part] at hmu ⊢
      refine ⟨⟨isShape_cons_iff.2 ⟨by omega, hmu.1.1, hmu.2⟩, ?_⟩, ?_⟩
      · simp only [List.sum_cons]; omega
      · simp [rowLen]
    · intro m1 _ m2 _ heq; exact List.tail_eq_of_cons_eq heq
    · intro lam hlam
      simp only [mem_coe, Set.mem_image, mem_filter, mem_Part] at hlam ⊢
      obtain ⟨⟨hsh, hsum⟩, hrow0⟩ := hlam
      cases lam with
      | nil => simp [rowLen] at hrow0; omega
      | cons a tl =>
        simp only [rowLen, List.getD_cons_zero] at hrow0
        subst hrow0
        have ha := isShape_cons_iff.1 hsh
        refine ⟨tl, ⟨⟨ha.2.1, ?_⟩, ha.2.2⟩, rfl⟩
        simp only [List.sum_cons] at hsum; omega
    · intro mu hmu
      rw [mem_filter, mem_Part] at hmu
      simp [fRow, fVec, hmu.1.1, hmu.2, show mu.sum + k = n by omega, show k ≠ 0 by omega]
  · -- k > n: both sides 0
    have hL : (Part n).filter (fun lam => rowLen lam 0 = k) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro lam hlam heq
      have hsum := (mem_Part.1 hlam).2
      have := rowLen_le_sum (lam := lam) 0
      omega
    unfold aShape
    rw [hL, Finset.sum_empty, Nat.cast_zero]
    symm
    apply Finset.sum_eq_zero
    intro mu _
    simp [fRow, show ¬ (mu.sum + k = n) by omega]

lemma fRow_U_decomp {n k : ℕ} (hk : 2 ≤ k) (hsec : n + 1 ≤ 2 * k) {mu : List ℕ}
    (hmu : IsShape mu) (hsum : mu.sum + k = n + 1) :
    fRow (n + 1) k mu = fRow n (k - 1) mu + U (fRow n k) mu := by
  have hrl_k : rowLen mu 0 ≤ k := by have := rowLen_le_sum (lam := mu) 0; omega
  have hsh_k : IsShape (k :: mu) := isShape_cons_iff.2 ⟨by omega, hmu, hrl_k⟩
  have hL : fRow (n + 1) k mu = U (fVec n) (k :: mu) := by
    rw [U_fVec]
    simp [fRow, hmu, hsum, hrl_k, show k ≠ 0 by omega]
  rw [hL]
  unfold U
  simp only [hsh_k, hmu, ↓reduceIte]
  -- Split removable rows of (k :: mu) into r = 0 and r = r' + 1
  have hrem_split : (Finset.range (k :: mu).length).filter (removable (k :: mu)) =
      (if rowLen mu 0 < k then {0} else ∅) ∪
      ((Finset.range mu.length).filter (removable mu)).image (· + 1) := by
    ext r
    simp only [mem_filter, mem_range, mem_union, mem_image, List.length_cons]
    constructor
    · rintro ⟨hr, hrem⟩
      cases r with
      | zero =>
        left
        have hlt : rowLen mu 0 < k := by simpa [removable, rowLen] using hrem.2
        simp [hlt]
      | succ r' =>
        right
        refine ⟨r', ⟨by omega, by omega, ?_⟩, rfl⟩
        simpa [removable, rowLen] using hrem.2
    · rintro (h0 | ⟨r', ⟨hr', hrem'⟩, rfl⟩)
      · split_ifs at h0 with hlt
        · rw [mem_singleton] at h0; subst h0
          exact ⟨by omega, by simp, by simpa [rowLen] using hlt⟩
        · simp at h0
      · exact ⟨by omega, by simp; omega, by simpa [rowLen] using hrem'.2⟩
  rw [hrem_split, Finset.sum_union]
  · rw [Finset.sum_image (fun _ _ _ _ h => Nat.succ.inj h)]
    have hterm0 : (∑ r ∈ (if rowLen mu 0 < k then ({0} : Finset ℕ) else ∅),
        fVec n (remBox (k :: mu) r)) = fRow n (k - 1) mu := by
      split_ifs with hlt
      · simp only [Finset.sum_singleton]
        have hrem0 : removable (k :: mu) 0 := ⟨by simp, by simpa [rowLen] using hlt⟩
        have hrb0 : remBox (k :: mu) 0 = (k - 1) :: mu := by
          apply shape_ext (isShape_remBox hsh_k hrem0) (isShape_cons_iff.2 ⟨by omega, hmu, by omega⟩)
          intro j
          rw [rowLen_remBox hsh_k hrem0 j]
          cases j <;> simp [rowLen]
        rw [hrb0]
        simp [fRow, hmu, show mu.sum + (k - 1) = n by omega, show rowLen mu 0 ≤ k - 1 by omega,
              show k - 1 ≠ 0 by omega]
      · simp only [Finset.sum_empty]
        simp [fRow, show ¬ (rowLen mu 0 ≤ k - 1) by omega]
    rw [hterm0]
    congr 1
    apply Finset.sum_congr rfl
    intro r' hr'
    rw [mem_filter] at hr'
    have hrem_s : removable (k :: mu) (r' + 1) :=
      ⟨by simp; exact hr'.2.1, by simpa [rowLen] using hr'.2.2⟩
    have hsh_r := isShape_remBox hmu hr'.2
    have hrl_r : rowLen (remBox mu r') 0 ≤ k := by
      rw [rowLen_remBox hmu hr'.2 0]
      split_ifs with h0
      · subst h0; omega
      · exact hrl_k
    have hrb_s : remBox (k :: mu) (r' + 1) = k :: remBox mu r' := by
      apply shape_ext (isShape_remBox hsh_k hrem_s) (isShape_cons_iff.2 ⟨by omega, hsh_r, hrl_r⟩)
      intro j
      rw [rowLen_remBox hsh_k hrem_s j]
      cases j with
      | zero => simp [rowLen]
      | succ j' =>
        simp only [Nat.succ_inj, rowLen, List.getD_cons_succ]
        exact (rowLen_remBox hmu hr'.2 j').symm
    rw [hrb_s]
    have hsr := sum_remBox hmu hr'.2
    simp [fRow, hsh_r, hrl_r, show (remBox mu r').sum + k = n by omega, show k ≠ 0 by omega]
  · rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [mem_image] at hx2
    rcases hx2 with ⟨y, _, rfl⟩
    split_ifs at hx1
    · simp at hx1
    · simp at hx1

lemma fRow_D_decomp {n k : ℕ} (hk : 1 ≤ k) (hsec : n ≤ 2 * k) {mu : List ℕ}
    (hmu : IsShape mu) (hsum : mu.sum + k = n) :
    ((n + 1 : ℕ) : ℚ) * fRow n k mu = fRow (n + 1) (k + 1) mu + D (fRow (n + 1) k) mu := by
  have hrl_k : rowLen mu 0 ≤ k := by have := rowLen_le_sum (lam := mu) 0; omega
  have hsh_k : IsShape (k :: mu) := isShape_cons_iff.2 ⟨by omega, hmu, hrl_k⟩
  have hL : ((n + 1 : ℕ) : ℚ) * fRow n k mu = D (fVec (n + 1)) (k :: mu) := by
    rw [D_fVec n hsh_k]
    simp [fRow, hmu, hsum, hrl_k, show k ≠ 0 by omega]
  rw [hL]
  unfold D
  simp only [hsh_k, hmu, ↓reduceIte]
  -- Split addable rows of (k :: mu) into r = 0 and r = r' + 1
  have hadd_split : (Finset.range ((k :: mu).length + 1)).filter (addable (k :: mu)) =
      insert 0 (((Finset.range (mu.length + 1)).filter (fun r' => addable mu r' ∧ (r' = 0 → rowLen mu 0 < k))).image (· + 1)) := by
    ext r
    simp only [mem_filter, mem_range, mem_insert, mem_image, List.length_cons]
    constructor
    · rintro ⟨hr, hadd⟩
      cases r with
      | zero => exact Or.inl rfl
      | succ r' =>
        right
        refine ⟨r', ⟨by omega, ⟨by omega, ?_⟩, ?_⟩, rfl⟩
        · cases r' with
          | zero => exact Or.inl rfl
          | succ r'' =>
            right
            rcases hadd.2 with h0 | hlt
            · omega
            · simpa [rowLen] using hlt
        · intro hr'0; subst hr'0
          rcases hadd.2 with h0 | hlt
          · omega
          · simpa [rowLen] using hlt
    · rintro (rfl | ⟨r', ⟨hr', hadd', hlt0⟩, rfl⟩)
      · exact ⟨by omega, Nat.zero_le _, Or.inl rfl⟩
      · refine ⟨by omega, by simp; omega, Or.inr ?_⟩
        cases r' with
        | zero => simpa [rowLen] using hlt0 rfl
        | succ r'' =>
          rcases hadd'.2 with h0 | hlt
          · omega
          · simpa [rowLen] using hlt
  rw [hadd_split, Finset.sum_insert (by simp),
      Finset.sum_image (fun _ _ _ _ h => Nat.succ.inj h)]
  have hterm0 : fVec (n + 1) (addBox (k :: mu) 0) = fRow (n + 1) (k + 1) mu := by
    have hadd0 : addable (k :: mu) 0 := ⟨Nat.zero_le _, Or.inl rfl⟩
    have hab0 : addBox (k :: mu) 0 = (k + 1) :: mu := by
      apply shape_ext (isShape_addBox hsh_k hadd0) (isShape_cons_iff.2 ⟨by omega, hmu, by omega⟩)
      intro j
      rw [rowLen_addBox hsh_k hadd0 j]
      cases j <;> simp [rowLen]
    rw [hab0]
    simp [fRow, hmu, show mu.sum + (k + 1) = n + 1 by omega, show rowLen mu 0 ≤ k + 1 by omega]
  rw [hterm0]
  congr 1
  -- The filtered image equals the full sum over addable mu, because when r'=0 and rowLen mu 0 = k,
  -- addBox mu 0 has rowLen 0 = k + 1 > k, so fRow (n+1) k (addBox mu 0) = 0!
  symm
  have hsub_add : (Finset.range (mu.length + 1)).filter (fun r' => addable mu r' ∧ (r' = 0 → rowLen mu 0 < k)) ⊆
      (Finset.range (mu.length + 1)).filter (addable mu) := by
    intro r' hr'; simp only [mem_filter] at hr' ⊢; exact ⟨hr'.1, hr'.2.1⟩
  rw [← Finset.sum_subset hsub_add]
  · apply Finset.sum_congr rfl
    intro r' hr'
    rw [mem_filter] at hr'
    have hadd_s : addable (k :: mu) (r' + 1) := by
      refine ⟨by simp; exact hr'.2.1.1, Or.inr ?_⟩
      cases r' with
      | zero => simpa [rowLen] using hr'.2.2 rfl
      | succ r'' =>
        rcases hr'.2.1.2 with h0 | hlt
        · omega
        · simpa [rowLen] using hlt
    have hsh_a := isShape_addBox hmu hr'.2.1
    have hrl_a : rowLen (addBox mu r') 0 ≤ k := by
      rw [rowLen_addBox hmu hr'.2.1 0]
      split_ifs with h0
      · subst h0; have := hr'.2.2 rfl; omega
      · exact hrl_k
    have hab_s : addBox (k :: mu) (r' + 1) = k :: addBox mu r' := by
      apply shape_ext (isShape_addBox hsh_k hadd_s) (isShape_cons_iff.2 ⟨by omega, hsh_a, hrl_a⟩)
      intro j
      rw [rowLen_addBox hsh_k hadd_s j]
      cases j with
      | zero => simp [rowLen]
      | succ j' =>
        simp only [Nat.succ_inj, rowLen, List.getD_cons_succ]
        exact (rowLen_addBox hmu hr'.2.1 j').symm
    rw [hab_s]
    have hsa := sum_addBox hmu hr'.2.1
    simp [fRow, hsh_a, hrl_a, show (addBox mu r').sum + k = n + 1 by omega, show k ≠ 0 by omega]
  · intro r' hr' hnot
    simp only [mem_filter, mem_range] at hr' hnot
    have hnot2 : ¬ (r' = 0 → rowLen mu 0 < k) := fun h => hnot ⟨hr'.1, hr'.2, h⟩
    push_neg at hnot2
    obtain ⟨rfl, hge⟩ := hnot2
    have hrl_a : rowLen (addBox mu 0) 0 = k + 1 := by
      rw [rowLen_addBox hmu hr'.2 0]; simp; omega
    simp [fRow, hrl_a]

-- Helper inner product over Part m
def ip (m : ℕ) (v w : List ℕ → ℚ) : ℚ := ∑ mu ∈ Part m, v mu * w mu

lemma ip_U_sq (m : ℕ) (v : List ℕ → ℚ) (hv : ∀ mu, mu ∉ Part m → v mu = 0) :
    ip (m + 1) (U v) (U v) = ip (m - 1) (D v) (D v) + ip m v v := by
  have h1 : ip (m + 1) (U v) (U v) = ip m v (D (U v)) := inner_U_eq_inner_D m v (U v)
  rw [h1]
  cases m with
  | zero =>
    have hUD0 : ∀ mu ∈ Part 0, U (D v) mu = 0 := by
      intro mu hmu
      have hnil : mu = [] := by
        obtain ⟨hsh, hsum⟩ := mem_Part.1 hmu
        cases mu with
        | nil => rfl
        | cons a tl => have := (isShape_cons_iff.1 hsh).1; simp at hsum; omega
      subst hnil; unfold U; simp
    have hD0 : ip 0 (D v) (D v) = 0 := by
      -- wait: D v [] = v [1] = 0 since [1] ∉ Part 0!
      unfold ip
      apply Finset.sum_eq_zero
      intro mu hmu
      have hsh := (mem_Part.1 hmu).1
      have hsum := (mem_Part.1 hmu).2
      have hDv0 : D v mu = 0 := by
        unfold D; simp only [hsh, ↓reduceIte]
        apply Finset.sum_eq_zero
        intro r hr; rw [mem_filter] at hr
        apply hv
        intro hmem
        have := (mem_Part.1 hmem).2
        have := sum_addBox hsh hr.2
        omega
      simp [hDv0]
    rw [hD0, zero_add]
    unfold ip
    apply Finset.sum_congr rfl
    intro mu hmu
    have hsh := (mem_Part.1 hmu).1
    have hdu := DU_sub_UD v hsh
    rw [hUD0 mu hmu, sub_zero] at hdu
    rw [hdu]
  | succ m' =>
    have h2 : ip (m' + 1) v (D (U v)) = ip (m' + 1) v (U (D v)) + ip (m' + 1) v v := by
      unfold ip
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro mu hmu
      have hdu := DU_sub_UD v (mem_Part.1 hmu).1
      calc v mu * D (U v) mu = v mu * (U (D v) mu + v mu) := by rw [← hdu]; ring
        _ = v mu * U (D v) mu + v mu * v mu := by ring
    have h3 : ip (m' + 1) v (U (D v)) = ip m' (D v) (D v) := by
      have hsym : ip (m' + 1) v (U (D v)) = ip (m' + 1) (U (D v)) v := by
        unfold ip; apply Finset.sum_congr rfl; intro mu _; ring
      rw [hsym]
      exact inner_U_eq_inner_D m' (D v) v
    rw [h2, h3]
    simp

lemma fRow_zero_of_not_mem (n k : ℕ) (hkn : k ≤ n) (mu : List ℕ) (hnot : mu ∉ Part (n - k)) :
    fRow n k mu = 0 := by
  unfold fRow
  by_cases hc : IsShape mu ∧ mu.sum + k = n ∧ rowLen mu 0 ≤ k
  · exfalso; apply hnot; rw [mem_Part]; exact ⟨hc.1, by omega⟩
  · simp [hc]

lemma Part_zero_eq : Part 0 = {[]} := by
  ext lam; simp only [mem_Part, mem_singleton]
  constructor
  · rintro ⟨hsh, hsum⟩
    cases lam with | nil => rfl | cons a tl => have := (isShape_cons_iff.1 hsh).1; simp at hsum; omega
  · rintro rfl; exact ⟨isShape_nil, rfl⟩

lemma Part_one_eq : Part 1 = {[1]} := by
  ext lam; simp only [mem_Part, mem_singleton]
  constructor
  · rintro ⟨hsh, hsum⟩
    cases lam with
    | nil => simp at hsum
    | cons a tl =>
      have ha := isShape_cons_iff.1 hsh
      simp only [List.sum_cons] at hsum
      have ha1 : a = 1 := by omega
      subst ha1
      cases tl with
      | nil => rfl
      | cons b tl' => have := (isShape_cons_iff.1 ha.2.1).1; simp at hsum; omega
  · rintro rfl; exact ⟨isShape_cons_iff.2 ⟨by omega, isShape_nil, by simp [rowLen]⟩, rfl⟩

lemma Part_two_eq : Part 2 = {[2], [1, 1]} := by
  ext lam; simp only [mem_Part, mem_insert, mem_singleton]
  constructor
  · rintro ⟨hsh, hsum⟩
    cases lam with
    | nil => simp at hsum
    | cons a tl =>
      have ha := isShape_cons_iff.1 hsh
      simp only [List.sum_cons] at hsum
      cases tl with
      | nil => left; simp at hsum; subst hsum; rfl
      | cons b tl' =>
        have hb := isShape_cons_iff.1 ha.2.1
        simp only [List.sum_cons] at hsum
        have hba : b ≤ a := by simpa [rowLen] using ha.2.2
        have ha1 : a = 1 := by omega
        have hb1 : b = 1 := by omega
        subst ha1; subst hb1
        cases tl' with
        | nil => right; rfl
        | cons c tl'' => have := (isShape_cons_iff.1 hb.2.1).1; simp at hsum; omega
  · rintro (rfl | rfl)
    · exact ⟨isShape_cons_iff.2 ⟨by omega, isShape_nil, by simp [rowLen]⟩, rfl⟩
    · exact ⟨isShape_cons_iff.2 ⟨by omega, isShape_cons_iff.2 ⟨by omega, isShape_nil, by simp [rowLen]⟩, by simp [rowLen]⟩, rfl⟩

lemma fShape_one_one : fShape 1 [1] = 1 := by
  unfold fShape
  have hsh : IsShape [1] := isShape_cons_iff.2 ⟨by omega, isShape_nil, by simp [rowLen]⟩
  simp only [hsh, List.sum_cons, List.sum_nil, add_zero, and_self, ↓reduceIte,
             List.length_cons, List.length_nil]
  have hfilt : (Finset.range 1).filter (removable [1]) = {0} := by
    ext r; simp only [mem_filter, mem_range, mem_singleton, removable, List.length_cons, List.length_nil]
    constructor
    · rintro ⟨hr, _, _⟩; omega
    · rintro rfl; exact ⟨by omega, by omega, by simp [rowLen]⟩
  rw [hfilt, Finset.sum_singleton]
  have hrb : remBox [1] 0 = [] := by simp [remBox, List.getD]
  rw [hrb]; rfl

lemma fShape_row_one {m : ℕ} (hm : 1 ≤ m) : fShape m [m] = 1 := by
  induction m with
  | zero => omega
  | succ m' ih =>
    cases m' with
    | zero => exact fShape_one_one
    | succ m'' =>
      unfold fShape
      have hsh : IsShape [m'' + 2] := isShape_cons_iff.2 ⟨by omega, isShape_nil, by simp [rowLen]⟩
      simp only [hsh, List.sum_cons, List.sum_nil, add_zero, and_self, ↓reduceIte,
                 List.length_cons, List.length_nil]
      have hfilt : (Finset.range 1).filter (removable [m'' + 2]) = {0} := by
        ext r; simp only [mem_filter, mem_range, mem_singleton, removable, List.length_cons, List.length_nil]
        constructor
        · rintro ⟨hr, _, _⟩; omega
        · rintro rfl; exact ⟨by omega, by omega, by simp [rowLen]⟩
      rw [hfilt, Finset.sum_singleton]
      have hrb : remBox [m'' + 2] 0 = [m'' + 1] := by simp [remBox, List.getD]
      rw [hrb]; exact ih (by omega)

lemma fShape_two_col : fShape 2 [1, 1] = 1 := by
  unfold fShape
  have hsh : IsShape [1, 1] :=
    isShape_cons_iff.2 ⟨by omega, isShape_cons_iff.2 ⟨by omega, isShape_nil, by simp [rowLen]⟩, by simp [rowLen]⟩
  simp only [hsh, List.sum_cons, List.sum_nil, add_zero, and_self, ↓reduceIte,
             List.length_cons, List.length_nil]
  have hfilt : (Finset.range 2).filter (removable [1, 1]) = {1} := by
    ext r; simp only [mem_filter, mem_range, mem_singleton, removable, List.length_cons, List.length_nil]
    constructor
    · rintro ⟨hr, _, hlt⟩
      interval_cases r
      · simp [rowLen] at hlt
      · rfl
    · rintro rfl; exact ⟨by omega, by omega, by simp [rowLen]⟩
  rw [hfilt, Finset.sum_singleton]
  have hrb : remBox [1, 1] 1 = [1] := by simp [remBox, List.getD]
  rw [hrb]; exact fShape_one_one

-- Our 5-line proof of R1 for aShape(n, k) whenever 1 <= n and n + 1 <= 2 * k!
lemma aShape_R1 {n k : ℕ} (hn : 1 ≤ n) (hsec : n + 1 ≤ 2 * k) :
    (aShape (n + 1) k : ℚ) + (n : ℚ)^2 * (aShape (n - 1) k : ℚ) =
    (aShape n (k + 1) : ℚ) + (2 * (n : ℚ) - 1) * (aShape n k : ℚ) + (aShape n (k - 1) : ℚ) := by
  by_cases hk1 : k = 1
  · subst hk1
    have hn1 : n = 1 := by omega
    subst hn1
    have h21 : aShape 2 1 = 1 := by
      unfold aShape; rw [Part_two_eq]
      have hf : ({[2], [1, 1]} : Finset (List ℕ)).filter (fun lam => rowLen lam 0 = 1) = {[1, 1]} := by
        ext lam; simp [rowLen]; aesop
      rw [hf, Finset.sum_singleton, fShape_two_col]; norm_num
    have h01 : aShape 0 1 = 0 := by
      unfold aShape; rw [Part_zero_eq]; simp [rowLen]
    have h12 : aShape 1 2 = 0 := by
      unfold aShape; rw [Part_one_eq]; simp [rowLen]
    have h11 : aShape 1 1 = 1 := by
      unfold aShape; rw [Part_one_eq]
      have hf : ({[1]} : Finset (List ℕ)).filter (fun lam => rowLen lam 0 = 1) = {[1]} := by
        ext lam; simp only [mem_filter, mem_singleton, and_iff_left_iff_imp]; rintro rfl; rfl
      rw [hf, Finset.sum_singleton, fShape_one_one]; norm_num
    have h10 : aShape 1 0 = 0 := by
      unfold aShape; rw [Part_one_eq]; simp [rowLen]
    simp [h21, h01, h12, h11, h10]; norm_num
  have hk2 : 2 ≤ k := by omega
  by_cases hkn : n < k
  · -- All terms are 0 except possibly aShape (n+1) k = 1 and aShape n (k-1) = 1 when k = n + 1!
    by_cases hkeq : k = n + 1
    · subst hkeq
      -- aShape (n+1) (n+1) = 1, aShape (n-1) (n+1) = 0, aShape n (n+2) = 0, aShape n (n+1) = 0, aShape n n = 1
      have hdiag : ∀ m : ℕ, 1 ≤ m → aShape m m = 1 := by
        intro m hm
        rw [← Nat.cast_inj (R := ℚ), aShape_eq_sum_fRow hm]
        simp only [Nat.sub_self]
        rw [Part_zero_eq, Finset.sum_singleton]
        have hfm := fShape_row_one hm
        simp [fRow, isShape_nil, rowLen, fVec, hfm, show m ≠ 0 by omega]
      have hzero : ∀ m j : ℕ, m < j → aShape m j = 0 := by
        intro m j hlt
        unfold aShape
        have hfilt : (Part m).filter (fun lam => rowLen lam 0 = j) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro lam hlam heq
          have h1 := (mem_Part.1 hlam).2
          have h2 := rowLen_le_sum (lam := lam) 0
          omega
        rw [hfilt, Finset.sum_empty]
      have h1 := hdiag (n + 1) (by omega)
      have h2 := hdiag n hn
      have h3 := hzero (n - 1) (n + 1) (by omega)
      have h4 := hzero n (n + 2) (by omega)
      have h5 := hzero n (n + 1) (by omega)
      simp [h1, h2, h3, h4, h5]
    · -- k >= n + 2: EVERY term is 0!
      have hzero : ∀ m j : ℕ, m < j → aShape m j = 0 := by
        intro m j hlt
        unfold aShape
        have hfilt : (Part m).filter (fun lam => rowLen lam 0 = j) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro lam hlam heq
          have h1 := (mem_Part.1 hlam).2
          have h2 := rowLen_le_sum (lam := lam) 0
          omega
        rw [hfilt, Finset.sum_empty]
      simp [hzero (n + 1) k (by omega), hzero (n - 1) k (by omega),
            hzero n (k + 1) (by omega), hzero n k (by omega), hzero n (k - 1) (by omega)]
  -- Main case: k <= n, 2 <= k, n + 1 <= 2 * k!
  have hkn_le : k ≤ n := by omega
  set m := n - k with hm_def
  have hnk : m + k = n := by omega
  -- Rewrite all 5 aShape terms as ip over Part!
  have ha_n1k : (aShape (n + 1) k : ℚ) = ip (m + 1) (fRow (n + 1) k) (fRow (n + 1) k) := by
    rw [aShape_eq_sum_fRow (by omega)]
    have : n + 1 - k = m + 1 := by omega
    rw [this]; unfold ip; simp only [sq]
  have ha_nk : (aShape n k : ℚ) = ip m (fRow n k) (fRow n k) := by
    rw [aShape_eq_sum_fRow (by omega), ← hm_def]; unfold ip; simp only [sq]
  have ha_nkm1 : (aShape n (k - 1) : ℚ) = ip (m + 1) (fRow n (k - 1)) (fRow n (k - 1)) := by
    rw [aShape_eq_sum_fRow (by omega)]
    have : n - (k - 1) = m + 1 := by omega
    rw [this]; unfold ip; simp only [sq]
  have ha_nkp1 : (aShape n (k + 1) : ℚ) = ip (m - 1) (fRow n (k + 1)) (fRow n (k + 1)) := by
    rw [aShape_eq_sum_fRow (by omega)]
    have : n - (k + 1) = m - 1 := by omega
    rw [this]; unfold ip; simp only [sq]
  have ha_nm1k : (aShape (n - 1) k : ℚ) = ip (m - 1) (fRow (n - 1) k) (fRow (n - 1) k) := by
    rw [aShape_eq_sum_fRow (by omega)]
    have : n - 1 - k = m - 1 := by omega
    rw [this]; unfold ip; simp only [sq]
  -- Handle m = 0 (i.e. k = n) separately in 5 lines, then m >= 1 cleanly!
  by_cases hm0 : m = 0
  · have hkeq : k = n := by omega
    rw [ha_n1k, ha_nm1k, ha_nkp1, ha_nk, ha_nkm1]
    simp only [hm0, Nat.zero_sub, Nat.zero_add, hkeq]
    have hU : ∀ mu ∈ Part 1, fRow (n + 1) n mu = fRow n (n - 1) mu + U (fRow n n) mu := fun mu hmu =>
      fRow_U_decomp (by omega) (by omega) (mem_Part.1 hmu).1 (by have := (mem_Part.1 hmu).2; omega)
    have hD : ∀ mu ∈ Part 0, ((n : ℚ)) * fRow (n - 1) (n - 1) mu =
        fRow n n mu + D (fRow n (n - 1)) mu := fun mu hmu => by
      have h1 := fRow_D_decomp (n := n - 1) (k := n - 1) (by omega) (by omega)
        (mem_Part.1 hmu).1 (by have := (mem_Part.1 hmu).2; omega)
      have hnn : n - 1 + 1 = n := by omega
      rw [hnn] at h1; exact h1
    have hfn1 : ∀ mu, fRow n (n + 1) mu = 0 := fun mu => by simp [fRow]; omega
    have hfnm1 : ∀ mu, fRow (n - 1) n mu = 0 := fun mu => by simp [fRow]; omega
    have hDn : ∀ mu ∈ Part 0, D (fRow n n) mu = 0 := by
      intro mu hmu; unfold D; simp only [(mem_Part.1 hmu).1, ↓reduceIte]
      apply Finset.sum_eq_zero; intro r hr; rw [mem_filter] at hr
      have := sum_addBox (mem_Part.1 hmu).1 hr.2
      have := (mem_Part.1 hmu).2
      simp [fRow]; omega
    have hEq1 : ip 1 (fRow (n + 1) n) (fRow (n + 1) n) =
        ip 1 (fRow n (n - 1)) (fRow n (n - 1)) + ip 1 (U (fRow n n)) (U (fRow n n)) +
        2 * ip 1 (fRow n (n - 1)) (U (fRow n n)) := by
      unfold ip
      rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro mu hmu; rw [hU mu hmu]; ring
    have hU2 : ip 1 (U (fRow n n)) (U (fRow n n)) = ip 0 (fRow n n) (fRow n n) := by
      have := ip_U_sq 0 (fRow n n) (by simpa using fRow_zero_of_not_mem n n le_rfl)
      have hD0 : ip 0 (D (fRow n n)) (D (fRow n n)) = 0 := by
        unfold ip; apply Finset.sum_eq_zero; intro mu hmu; simp [hDn mu hmu]
      linarith
    have hy : ip 1 (fRow n (n - 1)) (U (fRow n n)) = ip 0 (D (fRow n (n - 1))) (fRow n n) := by
      have hsym : ip 1 (fRow n (n - 1)) (U (fRow n n)) = ip 1 (U (fRow n n)) (fRow n (n - 1)) := by
        unfold ip; apply Finset.sum_congr rfl; intro mu _; ring
      rw [hsym]
      unfold ip
      rw [inner_U_eq_inner_D 0 (fRow n n) (fRow n (n - 1))]
      apply Finset.sum_congr rfl; intro mu _; ring
    have hDy : ip 0 (D (fRow n (n - 1))) (fRow n n) =
        (n : ℚ) * ip 0 (fRow (n - 1) (n - 1)) (fRow n n) - ip 0 (fRow n n) (fRow n n) := by
      unfold ip
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro mu hmu
      have hdm := hD mu hmu
      calc D (fRow n (n - 1)) mu * fRow n n mu
          = ((n : ℚ) * fRow (n - 1) (n - 1) mu - fRow n n mu) * fRow n n mu := by rw [hdm]; ring
        _ = (n : ℚ) * (fRow (n - 1) (n - 1) mu * fRow n n mu) - fRow n n mu * fRow n n mu := by ring
    have hdiag0 : ip 0 (fRow (n - 1) (n - 1)) (fRow n n) = ip 0 (fRow n n) (fRow n n) := by
      unfold ip
      rw [Part_zero_eq, Finset.sum_singleton, Finset.sum_singleton]
      have hrec0 := fRow_U_decomp (n := n - 1) (k := n) (by omega) (by omega) isShape_nil (by simp; omega)
      have hnn : n - 1 + 1 = n := by omega
      rw [hnn] at hrec0
      have hU_nil : U (fRow (n - 1) n) [] = 0 := by unfold U; simp
      rw [hU_nil, add_zero] at hrec0
      rw [hrec0]
    have hzero1 : ip 0 (fRow (n - 1) n) (fRow (n - 1) n) = 0 := by
      unfold ip; apply Finset.sum_eq_zero; intro mu _; simp [hfnm1]
    have hzero2 : ip 0 (fRow n (n + 1)) (fRow n (n + 1)) = 0 := by
      unfold ip; apply Finset.sum_eq_zero; intro mu _; simp [hfn1]
    rw [hzero1, hzero2, hEq1, hU2, hy, hDy, hdiag0]
    ring
  -- General case: m >= 1!
  have hm1 : 1 ≤ m := by omega
  have h1_eq : ∀ mu ∈ Part (m + 1),
      fRow (n + 1) k mu = fRow n (k - 1) mu + U (fRow n k) mu := fun mu hmu =>
    fRow_U_decomp hk2 hsec (mem_Part.1 hmu).1 (by have := (mem_Part.1 hmu).2; omega)
  have h2_eq : ∀ mu ∈ Part (m - 1),
      (n : ℚ) * fRow (n - 1) k mu = fRow n (k + 1) mu + D (fRow n k) mu := fun mu hmu => by
    have h := fRow_D_decomp (n := n - 1) (k := k) (by omega) (by omega)
      (mem_Part.1 hmu).1 (by have := (mem_Part.1 hmu).2; omega)
    have hnn : n - 1 + 1 = n := by omega
    rw [hnn] at h; exact h
  have h3_eq : ∀ mu ∈ Part m,
      (n : ℚ) * fRow (n - 1) (k - 1) mu = fRow n k mu + D (fRow n (k - 1)) mu := fun mu hmu => by
    have h := fRow_D_decomp (n := n - 1) (k := k - 1) (by omega) (by omega)
      (mem_Part.1 hmu).1 (by have := (mem_Part.1 hmu).2; omega)
    have hnn : n - 1 + 1 = n := by omega
    have hkk : k - 1 + 1 = k := by omega
    rw [hnn, hkk] at h; exact h
  have h4_eq : ∀ mu ∈ Part m,
      fRow n k mu = fRow (n - 1) (k - 1) mu + U (fRow (n - 1) k) mu := fun mu hmu => by
    have h := fRow_U_decomp (n := n - 1) (k := k) hk2 (by omega)
      (mem_Part.1 hmu).1 (by have := (mem_Part.1 hmu).2; omega)
    have hnn : n - 1 + 1 = n := by omega
    rw [hnn] at h; exact h
  -- Define y = <fRow n (k-1), U (fRow n k)>, y' = <fRow n (k+1), D (fRow n k)>, z = <fRow n k, fRow (n-1) (k-1)>
  set y := ip (m + 1) (fRow n (k - 1)) (U (fRow n k))
  set y' := ip (m - 1) (fRow n (k + 1)) (D (fRow n k))
  set z := ip m (fRow n k) (fRow (n - 1) (k - 1))
  set d2 := ip (m - 1) (D (fRow n k)) (D (fRow n k))
  -- Eq A: a(n+1, k) = a(n, k-1) + d2 + a(n, k) + 2*y
  have hEqA : ip (m + 1) (fRow (n + 1) k) (fRow (n + 1) k) =
      ip (m + 1) (fRow n (k - 1)) (fRow n (k - 1)) + d2 + ip m (fRow n k) (fRow n k) + 2 * y := by
    have hexp : ip (m + 1) (fRow (n + 1) k) (fRow (n + 1) k) =
        ip (m + 1) (fRow n (k - 1)) (fRow n (k - 1)) +
        ip (m + 1) (U (fRow n k)) (U (fRow n k)) + 2 * y := by
      dsimp only [y]; unfold ip
      rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro mu hmu; rw [h1_eq mu hmu]; ring
    rw [hexp, ip_U_sq m (fRow n k) (fRow_zero_of_not_mem n k hkn_le)]
    ring
  -- Eq B: n^2 * a(n-1, k) = a(n, k+1) + d2 + 2*y'
  have hEqB : (n : ℚ)^2 * ip (m - 1) (fRow (n - 1) k) (fRow (n - 1) k) =
      ip (m - 1) (fRow n (k + 1)) (fRow n (k + 1)) + d2 + 2 * y' := by
    dsimp only [d2, y']; unfold ip
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro mu hmu
    have h2 := h2_eq mu hmu
    calc (n : ℚ)^2 * (fRow (n - 1) k mu * fRow (n - 1) k mu)
        = ((n : ℚ) * fRow (n - 1) k mu) * ((n : ℚ) * fRow (n - 1) k mu) := by ring
      _ = (fRow n (k + 1) mu + D (fRow n k) mu) * (fRow n (k + 1) mu + D (fRow n k) mu) := by rw [h2]
      _ = _ := by ring
  -- Eq C: a(n, k) + y = n * z
  have hEqC : ip m (fRow n k) (fRow n k) + y = (n : ℚ) * z := by
    have hy_adj : y = ip m (D (fRow n (k - 1))) (fRow n k) := by
      have hsym : y = ip (m + 1) (U (fRow n k)) (fRow n (k - 1)) := by
        dsimp only [y]; unfold ip; apply Finset.sum_congr rfl; intro mu _; ring
      rw [hsym]
      unfold ip
      rw [inner_U_eq_inner_D m (fRow n k) (fRow n (k - 1))]
      apply Finset.sum_congr rfl; intro mu _; ring
    rw [hy_adj]
    dsimp only [z]; unfold ip
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro mu hmu
    have h3 := h3_eq mu hmu
    calc fRow n k mu * fRow n k mu + D (fRow n (k - 1)) mu * fRow n k mu
        = (fRow n k mu + D (fRow n (k - 1)) mu) * fRow n k mu := by ring
      _ = ((n : ℚ) * fRow (n - 1) (k - 1) mu) * fRow n k mu := by rw [← h3]
      _ = (n : ℚ) * (fRow n k mu * fRow (n - 1) (k - 1) mu) := by ring
  -- Eq D: d2 + y' = n * a(n, k) - n * z
  have hEqD : d2 + y' = (n : ℚ) * ip m (fRow n k) (fRow n k) - (n : ℚ) * z := by
    have h1 : d2 + y' = (n : ℚ) * ip (m - 1) (fRow (n - 1) k) (D (fRow n k)) := by
      dsimp only [d2, y']; unfold ip
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro mu hmu
      have h2 := h2_eq mu hmu
      calc D (fRow n k) mu * D (fRow n k) mu + fRow n (k + 1) mu * D (fRow n k) mu
          = (fRow n (k + 1) mu + D (fRow n k) mu) * D (fRow n k) mu := by ring
        _ = ((n : ℚ) * fRow (n - 1) k mu) * D (fRow n k) mu := by rw [← h2]
        _ = (n : ℚ) * (fRow (n - 1) k mu * D (fRow n k) mu) := by ring
    have h2 : ip (m - 1) (fRow (n - 1) k) (D (fRow n k)) = ip m (U (fRow (n - 1) k)) (fRow n k) := by
      have hmp : m - 1 + 1 = m := by omega
      have h := inner_U_eq_inner_D (m - 1) (fRow (n - 1) k) (fRow n k)
      rw [hmp] at h
      exact h.symm
    have h3 : ip m (U (fRow (n - 1) k)) (fRow n k) = ip m (fRow n k) (fRow n k) - z := by
      dsimp only [z]; unfold ip
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro mu hmu
      have h4 := h4_eq mu hmu
      calc U (fRow (n - 1) k) mu * fRow n k mu
          = (fRow n k mu - fRow (n - 1) (k - 1) mu) * fRow n k mu := by rw [h4]; ring
        _ = fRow n k mu * fRow n k mu - fRow n k mu * fRow (n - 1) (k - 1) mu := by ring
    rw [h1, h2, h3]; ring
  rw [ha_n1k, ha_nm1k, ha_nkp1, ha_nk, ha_nkm1]
  linarith

-- ============================================================================
-- Part 3: Young-Frobenius Formula via Lagrange Interpolation
-- ============================================================================

-- Lagrange residue identity: for distinct x_0, ..., x_{l-1} : ℚ,
-- ∑ r, x r * ∏_{j ≠ r} (x r - 1 - x j) / (x r - x j) = (∑ r, x r) - l*(l-1)/2
lemma poly_eq_zero_of_roots {p : Polynomial ℚ} {l : ℕ} {x : Fin l → ℚ}
    (hinj : Function.Injective x) (hdeg : p.natDegree < l)
    (hroot : ∀ r : Fin l, p.eval (x r) = 0) : p = 0 := by
  by_contra hp
  have hsub : (Finset.univ.image x).val ⊆ p.roots := by
    intro a ha
    rw [Finset.mem_val, Finset.mem_image] at ha
    rcases ha with ⟨r, _, rfl⟩
    exact (Polynomial.mem_roots hp).2 (hroot r)
  have hnd : (Finset.univ.image x).val.Nodup := (Finset.univ.image x).nodup
  have hle : (Finset.univ.image x).card ≤ p.roots.card :=
    Multiset.card_le_card (Multiset.le_iff_subset hnd |>.2 hsub)
  have hcard : (Finset.univ.image x).card = l := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  have hroots : p.roots.card ≤ p.natDegree := Polynomial.card_roots' p
  omega

lemma prod_X_sub_coeff_top {ι : Type*} (s : Finset ι) (f : ι → ℚ) :
    let P : Polynomial ℚ := ∏ j ∈ s, (X - C (f j))
    P.natDegree = s.card ∧ P.coeff s.card = 1 ∧
    (0 < s.card → P.coeff (s.card - 1) = -(∑ j ∈ s, f j)) ∧
    (1 < s.card → P.coeff (s.card - 2) =
      ((∑ j ∈ s, f j)^2 - ∑ j ∈ s, (f j)^2) / 2) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert a s ha ih =>
    rcases ih with ⟨hdeg, htop, hm1, hm2⟩
    set P : Polynomial ℚ := ∏ j ∈ s, (X - C (f j))
    have hP_ins : ∏ j ∈ insert a s, (X - C (f j)) = (X - C (f a)) * P :=
      Finset.prod_insert ha
    have hcard : (insert a s).card = s.card + 1 := Finset.card_insert_of_notMem ha
    have hP_monic : P.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, htop]
    have hX_monic : (X - C (f a) : Polynomial ℚ).Monic := Polynomial.monic_X_sub_C _
    have hdeg_ins : ((X - C (f a)) * P).natDegree = s.card + 1 := by
      rw [Polynomial.natDegree_mul (hX_monic.ne_zero) (hP_monic.ne_zero),
          Polynomial.natDegree_X_sub_C, hdeg]; omega
    have hcoeff_mul : ∀ k, ((X - C (f a)) * P).coeff (k + 1) = P.coeff k - f a * P.coeff (k + 1) := by
      intro k
      rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
    rw [hP_ins, hcard]
    refine ⟨hdeg_ins, ?_, ?_, ?_⟩
    · rw [hcoeff_mul s.card, htop, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      ring
    · intro _
      simp only [Nat.add_sub_cancel]
      cases hs : s.card with
      | zero =>
        have hse : s = ∅ := Finset.card_eq_zero.1 hs
        subst hse
        simp [P]
      | succ m =>
        rw [hcoeff_mul m]
        have h1 : P.coeff m = -(∑ j ∈ s, f j) := by
          have := hm1 (by omega); rwa [hs, Nat.add_sub_cancel] at this
        have h2 : P.coeff (m + 1) = 1 := by rwa [← hs]
        rw [h1, h2, Finset.sum_insert ha]
        ring
    · intro hgt
      have hsc : 1 ≤ s.card := by omega
      have hsub2 : s.card + 1 - 2 = (s.card - 1) := by omega
      rw [hsub2]
      cases hs : s.card with
      | zero => omega
      | succ m =>
        cases m with
        | zero =>
          -- s has 1 element b
          obtain ⟨b, rfl⟩ := Finset.card_eq_one.1 hs
          have hne : a ≠ b := fun h => ha (by simp [h])
          simp only [Nat.add_sub_cancel, Finset.sum_insert ha, Finset.sum_singleton]
          have : ((X - C (f a)) * (X - C (f b))).coeff 0 = f a * f b := by
            simp [Polynomial.coeff_zero_eq_eval_zero]
          have hPeq : P = X - C (f b) := by simp [P]
          rw [hPeq, this]
          ring
        | succ m' =>
          have hsub : m' + 1 + 1 - 1 = m' + 1 := by omega
          rw [hsub, hcoeff_mul m']
          have h1 : P.coeff (m' + 1) = -(∑ j ∈ s, f j) := by
            have := hm1 (by omega); rwa [hs, show m' + 1 + 1 - 1 = m' + 1 by omega] at this
          have h2 : P.coeff m' = ((∑ j ∈ s, f j)^2 - ∑ j ∈ s, (f j)^2) / 2 := by
            have := hm2 (by omega); rwa [hs, show m' + 1 + 1 - 2 = m' by omega] at this
          rw [h1, h2, Finset.sum_insert ha, Finset.sum_insert ha]
          ring

lemma lagrange_sum_id (l : ℕ) (hl : 1 ≤ l) (x : Fin l → ℚ) (hinj : Function.Injective x) :
    ∑ r : Fin l, x r * ∏ j ∈ Finset.univ.erase r, (x r - 1 - x j) / (x r - x j) =
    (∑ r : Fin l, x r) - ((l * (l - 1) : ℕ) : ℚ) / 2 := by
  let P1 : Polynomial ℚ := ∏ j : Fin l, (X - C (x j + 1))
  let P2 : Polynomial ℚ := ∏ j : Fin l, (X - C (x j))
  let H : Polynomial ℚ := X * P1 - (X - C (l : ℚ)) * P2
  have hP1 := prod_X_sub_coeff_top (Finset.univ : Finset (Fin l)) (fun j => x j + 1)
  have hP2 := prod_X_sub_coeff_top (Finset.univ : Finset (Fin l)) x
  simp only [Finset.card_fin] at hP1 hP2
  -- Compute coeff of H at l + 1, l, l - 1 and show natDegree H < l
  have hH_coeff_ge : ∀ d, l ≤ d → H.coeff d = 0 := by
    intro d hd
    have hsub : H.coeff d = (X * P1).coeff d - ((X - C (l : ℚ)) * P2).coeff d :=
      Polynomial.coeff_sub _ _ d
    rw [hsub]
    by_cases hd1 : d = l
    · rw [hd1]
      have h1 : (X * P1).coeff l = P1.coeff (l - 1) := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
        simp [Polynomial.coeff_X_mul]
      have h2 : ((X - C (l : ℚ)) * P2).coeff l = P2.coeff (l - 1) - (l : ℚ) * P2.coeff l := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
        rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
        simp
      rw [h1, h2, hP1.2.2.1 (by omega), hP2.2.2.1 (by omega), hP2.2.1]
      simp [Finset.sum_add_distrib]; ring
    · by_cases hd2 : d = l + 1
      · rw [hd2]
        rw [Polynomial.coeff_X_mul, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul,
            Polynomial.coeff_C_mul, hP1.2.1, hP2.2.1,
            Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hP2.1]; omega)]
        ring
      · have hgt : l + 1 < d := by omega
        have hdP1 : (X * P1).natDegree ≤ l + 1 := by
          exact le_trans (Polynomial.natDegree_mul_le) (by rw [Polynomial.natDegree_X, hP1.1]; omega)
        have hdP2 : ((X - C (l : ℚ)) * P2).natDegree ≤ l + 1 := by
          exact le_trans (Polynomial.natDegree_mul_le) (by rw [Polynomial.natDegree_X_sub_C, hP2.1]; omega)
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), sub_zero]
  have hH_deg : H.natDegree < l := by
    by_cases hH0 : H = 0
    · rw [hH0]; simp; omega
    · by_contra hge
      have hne := Polynomial.leadingCoeff_ne_zero.2 hH0
      rw [Polynomial.leadingCoeff] at hne
      exact hne (hH_coeff_ge H.natDegree (by omega))
  have hH_top : H.coeff (l - 1) = ((l * (l - 1) : ℕ) : ℚ) / 2 - ∑ j : Fin l, x j := by
    cases l with
    | zero => omega
    | succ m =>
      cases m with
      | zero =>
        simp only [Nat.add_sub_cancel, Nat.zero_add, mul_zero, Nat.cast_zero, zero_div, zero_sub]
        have : H.coeff 0 = H.eval 0 := Polynomial.coeff_zero_eq_eval_zero H
        rw [this]
        simp [H, P1, P2, Fin.sum_univ_one]
      | succ m' =>
        have h1 : (X * P1).coeff (m' + 1) = P1.coeff m' := Polynomial.coeff_X_mul P1 m'
        have h2 : ((X - C ((m' + 2 : ℕ) : ℚ)) * P2).coeff (m' + 1) =
            P2.coeff m' - ((m' + 2 : ℕ) : ℚ) * P2.coeff (m' + 1) := by
          rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
        have hsub : H.coeff (m' + 1 + 1 - 1) =
            (X * P1).coeff (m' + 1) - ((X - C ((m' + 2 : ℕ) : ℚ)) * P2).coeff (m' + 1) := by
          simp only [H, Nat.add_sub_cancel, Polynomial.coeff_sub]
        rw [hsub, h1, h2]
        have hp1 := hP1.2.2.2 (by omega)
        have hp2 := hP2.2.2.2 (by omega)
        have hp2m1 := hP2.2.2.1 (by omega)
        simp only [show m' + 1 + 1 - 2 = m' by omega, show m' + 1 + 1 - 1 = m' + 1 by omega] at hp1 hp2 hp2m1
        rw [hp1, hp2, hp2m1]
        have hsum1 : ∑ j : Fin (m' + 2), (x j + 1) = (∑ j : Fin (m' + 2), x j) + (m' + 2 : ℚ) := by
          rw [Finset.sum_add_distrib]; simp
        have hsum2 : ∑ j : Fin (m' + 2), (x j + 1)^2 =
            (∑ j : Fin (m' + 2), (x j)^2) + 2 * (∑ j : Fin (m' + 2), x j) + (m' + 2 : ℚ) := by
          have : ∀ j : Fin (m' + 2), (x j + 1)^2 = (x j)^2 + 2 * x j + 1 := fun j => by ring
          simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum]
          simp
        rw [hsum1, hsum2]
        have hmul_nat : (((m' + 2) * (m' + 1) : ℕ) : ℚ) = ((m' : ℚ) + 2) * ((m' : ℚ) + 1) := by
          push_cast; ring
        have hsub_nat : m' + 1 + 1 - 1 = m' + 1 := by omega
        rw [hsub_nat]
        push_cast
        ring
  -- Build Lagrange interpolant L of H
  let L : Polynomial ℚ := ∑ r : Fin l,
    C (H.eval (x r) / ∏ j ∈ Finset.univ.erase r, (x r - x j)) *
    ∏ j ∈ Finset.univ.erase r, (X - C (x j))
  have hL_deg : L.natDegree < l := by
    have hle : L.natDegree ≤ l - 1 := by
      apply Polynomial.natDegree_sum_le_of_forall_le
      intro r _
      refine le_trans Polynomial.natDegree_mul_le ?_
      rw [Polynomial.natDegree_C, zero_add]
      have hpr := prod_X_sub_coeff_top (Finset.univ.erase r) x
      rw [hpr.1, Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_fin]
    omega
  have hL_eval : ∀ r : Fin l, L.eval (x r) = H.eval (x r) := by
    intro r
    simp only [L, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
               Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X]
    rw [Finset.sum_eq_single r]
    · have hne : (∏ j ∈ Finset.univ.erase r, (x r - x j)) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]
        intro j hj
        rw [Finset.mem_erase] at hj
        exact sub_ne_zero.2 fun h => hj.1 (hinj h.symm)
      exact div_mul_cancel₀ _ hne
    · intro s _ hsr
      have hr_mem : r ∈ Finset.univ.erase s := Finset.mem_erase.2 ⟨hsr.symm, Finset.mem_univ r⟩
      rw [Finset.prod_eq_zero (f := fun j => x r - x j) hr_mem (sub_self (x r)), mul_zero]
    · intro h; exact absurd (Finset.mem_univ r) h
  have hHL : H = L := by
    have hdiff : H - L = 0 := by
      apply poly_eq_zero_of_roots hinj
      · exact lt_of_le_of_lt (Polynomial.natDegree_sub_le H L) (max_lt hH_deg hL_deg)
      · intro r; simp [hL_eval r]
    exact sub_eq_zero.1 hdiff
  -- Compute H.eval (x r) and L.coeff (l - 1)!
  have hH_eval : ∀ r : Fin l, H.eval (x r) = -(x r * ∏ j ∈ Finset.univ.erase r, (x r - 1 - x j)) := by
    intro r
    have hP2_0 : P2.eval (x r) = 0 := by
      simp only [P2, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      exact Finset.prod_eq_zero (Finset.mem_univ r) (sub_self _)
    simp only [H, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, hP2_0, mul_zero, sub_zero]
    simp only [P1, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r)]
    have h1 : x r - (x r + 1) = -1 := by ring
    rw [h1]
    have h2 : ∀ j ∈ Finset.univ.erase r, x r - (x j + 1) = x r - 1 - x j := fun j _ => by ring
    rw [Finset.prod_congr rfl h2]
    ring
  have hL_top : L.coeff (l - 1) = ∑ r : Fin l, H.eval (x r) / ∏ j ∈ Finset.univ.erase r, (x r - x j) := by
    simp only [L, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
    apply Finset.sum_congr rfl
    intro r _
    have hpr := prod_X_sub_coeff_top (Finset.univ.erase r) x
    rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_fin] at hpr
    rw [hpr.2.1, mul_one]
  have hEq : H.coeff (l - 1) = L.coeff (l - 1) := congrArg (fun p => p.coeff (l - 1)) hHL
  rw [hH_top, hL_top] at hEq
  have hrhs : ∑ r : Fin l, H.eval (x r) / ∏ j ∈ Finset.univ.erase r, (x r - x j) =
      -(∑ r : Fin l, x r * ∏ j ∈ Finset.univ.erase r, (x r - 1 - x j) / (x r - x j)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro r _
    rw [hH_eval r, Finset.prod_div_distrib]
    ring
  rw [hrhs] at hEq
  linarith

-- Young-Frobenius formula phi(n, lam)
def shiftCoords (lam : List ℕ) (i : Fin lam.length) : ℕ :=
  lam[i] + lam.length - 1 - i.val

def phi (n : ℕ) (lam : List ℕ) : ℚ :=
  if h : IsShape lam ∧ lam.sum = n then
    ((n.factorial : ℕ) : ℚ) *
    (∏ i : Fin lam.length, ∏ j ∈ Finset.univ.filter (fun j : Fin lam.length => i.val < j.val),
      ((shiftCoords lam i : ℚ) - (shiftCoords lam j : ℚ))) /
    (∏ i : Fin lam.length, ((shiftCoords lam i).factorial : ℚ))
  else 0

lemma shiftCoords_strictAnti {lam : List ℕ} (h : IsShape lam) :
    StrictAnti (shiftCoords lam) := by
  intro i j hij
  unfold shiftCoords
  have hle : lam[j] ≤ lam[i] := by
    have := rowLen_antitone h (le_of_lt hij)
    rwa [rowLen_eq_getElem i.isLt, rowLen_eq_getElem j.isLt] at this
  have hi_lt : i.val < lam.length := i.isLt
  have hj_lt : j.val < lam.length := j.isLt
  have hij' : i.val < j.val := hij
  omega

lemma sum_shiftCoords {lam : List ℕ} (h : IsShape lam) :
    (∑ i : Fin lam.length, (shiftCoords lam i : ℚ)) -
    ((lam.length * (lam.length - 1) : ℕ) : ℚ) / 2 = (lam.sum : ℚ) := by
  have h1 : ∀ i : Fin lam.length,
      (shiftCoords lam i : ℚ) = (lam[i] : ℚ) + ((lam.length - 1 - i.val : ℕ) : ℚ) := by
    intro i
    unfold shiftCoords
    have hi : i.val < lam.length := i.isLt
    have : lam[i] + lam.length - 1 - i.val = lam[i] + (lam.length - 1 - i.val) := by omega
    rw [this]; push_cast; ring
  simp_rw [h1, Finset.sum_add_distrib]
  have hsum_lam : ∑ i : Fin lam.length, (lam[i] : ℚ) = (lam.sum : ℚ) := by
    rw [← Nat.cast_sum]
    congr 1
    rw [← List.sum_ofFn]
    congr 1
    exact List.ofFn_getElem
  have hsum_idx : ∑ i : Fin lam.length, ((lam.length - 1 - i.val : ℕ) : ℚ) =
      ((lam.length * (lam.length - 1) : ℕ) : ℚ) / 2 := by
    rw [← Nat.cast_sum]
    have hnat : 2 * (∑ i : Fin lam.length, (lam.length - 1 - i.val)) = lam.length * (lam.length - 1) := by
      have hrev : ∑ i : Fin lam.length, (lam.length - 1 - i.val) = ∑ k ∈ Finset.range lam.length, k := by
        apply Finset.sum_nbij (fun i => lam.length - 1 - i.val)
        · intro i _; rw [mem_range]; omega
        · intro i1 _ i2 _ heq; dsimp only at heq; ext; omega
        · intro k hk
          rw [Set.mem_image]
          simp only [mem_coe, mem_range, mem_univ, true_and] at hk ⊢
          exact ⟨⟨lam.length - 1 - k, by omega⟩, by dsimp only; omega⟩
        · intro _ _; rfl
      rw [hrev, mul_comm]
      exact Finset.sum_range_id_mul_two lam.length
    have hq : (2 : ℚ) * ((∑ i : Fin lam.length, (lam.length - 1 - i.val) : ℕ) : ℚ) =
        ((lam.length * (lam.length - 1) : ℕ) : ℚ) := by exact_mod_cast hnat
    linarith
  rw [hsum_lam, hsum_idx]
  ring

-- Helper: Vandermonde product ratio when decrementing coordinate r by 1
lemma vander_ratio {l : ℕ} (x : Fin l → ℚ) (r : Fin l)
    (hinj : Function.Injective x) :
    let x' : Fin l → ℚ := fun i => if i = r then x r - 1 else x i
    (∏ i : Fin l, ∏ j ∈ Finset.univ.filter (fun j : Fin l => i.val < j.val), (x' i - x' j)) =
    (∏ i : Fin l, ∏ j ∈ Finset.univ.filter (fun j : Fin l => i.val < j.val), (x i - x j)) *
    (∏ j ∈ Finset.univ.erase r, (x r - 1 - x j) / (x r - x j)) := by
  intro x'
  have hne : ∀ j ∈ Finset.univ.erase r, x r - x j ≠ 0 := by
    intro j hj; rw [mem_erase] at hj
    exact sub_ne_zero.2 fun h => hj.1 (hinj h.symm)
  rw [Finset.prod_div_distrib]
  have hden_ne : (∏ j ∈ Finset.univ.erase r, (x r - x j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 hne
  rw [mul_div_assoc', eq_div_iff hden_ne]
  -- Split erase r into {j < r} and {j > r}!
  have herase : Finset.univ.erase r =
      Finset.univ.filter (fun j : Fin l => j.val < r.val) ∪
      Finset.univ.filter (fun j : Fin l => r.val < j.val) := by
    ext j; simp only [mem_erase, mem_univ, and_true, true_and, mem_union, mem_filter]
    constructor
    · intro hne; have : j.val ≠ r.val := fun h => hne (Fin.ext h); omega
    · rintro (h | h) rfl
      · exact lt_irrefl _ h
      · exact lt_irrefl _ h
  have hdisj : Disjoint (Finset.univ.filter (fun j : Fin l => j.val < r.val))
      (Finset.univ.filter (fun j : Fin l => r.val < j.val)) := by
    rw [Finset.disjoint_left]; intro j h1 h2; simp at h1 h2; omega
  -- Split double product into pairs touching r and pairs not touching r
  let pairs := (Finset.univ : Finset (Fin l)).sigma fun i =>
    Finset.univ.filter (fun j : Fin l => i.val < j.val)
  have hP : ∀ (y : Fin l → ℚ),
      (∏ i : Fin l, ∏ j ∈ Finset.univ.filter (fun j : Fin l => i.val < j.val), (y i - y j)) =
      (∏ p ∈ pairs.filter (fun p => p.1 ≠ r ∧ p.2 ≠ r), (y p.1 - y p.2)) *
      (∏ j ∈ Finset.univ.filter (fun j : Fin l => j.val < r.val), (y j - y r)) *
      (∏ j ∈ Finset.univ.filter (fun j : Fin l => r.val < j.val), (y r - y j)) := by
    intro y
    have hsig : (∏ i : Fin l, ∏ j ∈ Finset.univ.filter (fun j : Fin l => i.val < j.val), (y i - y j)) =
        ∏ p ∈ pairs, (y p.1 - y p.2) :=
      (Finset.prod_sigma (Finset.univ : Finset (Fin l))
        (fun i => Finset.univ.filter (fun j : Fin l => i.val < j.val))
        (fun p : (_ : Fin l) × Fin l => y p.1 - y p.2)).symm
    rw [hsig]
    have hpart : pairs =
        (pairs.filter (fun p => p.1 ≠ r ∧ p.2 ≠ r)) ∪
        ((Finset.univ.filter (fun j : Fin l => j.val < r.val)).map
          ⟨fun j => Sigma.mk j r, fun _ _ h => by simpa using h⟩ ∪
         (Finset.univ.filter (fun j : Fin l => r.val < j.val)).map
          ⟨fun j => Sigma.mk r j, fun _ _ h => by simpa using h⟩) := by
      ext ⟨i, j⟩
      simp only [pairs, mem_sigma, mem_univ, true_and, mem_filter, mem_union, mem_map,
                 Function.Embedding.coeFn_mk]
      constructor
      · intro hij
        by_cases hi : i = r
        · subst hi; right; right; exact ⟨j, hij, rfl⟩
        · by_cases hj : j = r
          · subst hj; right; left; exact ⟨i, hij, rfl⟩
          · left; exact ⟨hij, hi, hj⟩
      · rintro (⟨hij, _, _⟩ | ⟨k, hk, heq⟩ | ⟨k, hk, heq⟩)
        · exact hij
        · cases heq; exact hk
        · cases heq; exact hk
    have hd1 : Disjoint (pairs.filter (fun p => p.1 ≠ r ∧ p.2 ≠ r))
        ((Finset.univ.filter (fun j : Fin l => j.val < r.val)).map
          ⟨fun j => Sigma.mk j r, fun _ _ h => by simpa using h⟩ ∪
         (Finset.univ.filter (fun j : Fin l => r.val < j.val)).map
          ⟨fun j => Sigma.mk r j, fun _ _ h => by simpa using h⟩) := by
      rw [Finset.disjoint_left]
      intro ⟨i, j⟩ h1 h2
      simp only [mem_filter] at h1
      simp only [mem_union, mem_map, Function.Embedding.coeFn_mk] at h2
      rcases h2 with ⟨k, _, heq⟩ | ⟨k, _, heq⟩
      · cases heq; exact h1.2.2 rfl
      · cases heq; exact h1.2.1 rfl
    have hd2 : Disjoint
        ((Finset.univ.filter (fun j : Fin l => j.val < r.val)).map
          ⟨fun j => Sigma.mk j r, fun _ _ h => by simpa using h⟩)
        ((Finset.univ.filter (fun j : Fin l => r.val < j.val)).map
          ⟨fun j => Sigma.mk r j, fun _ _ h => by simpa using h⟩) := by
      rw [Finset.disjoint_left]
      intro ⟨i, j⟩ h1 h2
      simp only [mem_map, mem_filter, Function.Embedding.coeFn_mk] at h1 h2
      rcases h1 with ⟨k1, hk1, heq1⟩
      rcases h2 with ⟨k2, hk2, heq2⟩
      cases heq1; cases heq2; omega
    conv_lhs => rw [hpart]
    rw [Finset.prod_union hd1, Finset.prod_union hd2, Finset.prod_map, Finset.prod_map]
    rw [mul_assoc]; rfl
  rw [hP x', hP x, herase, Finset.prod_union hdisj, Finset.prod_union hdisj]
  have hsame : ∏ p ∈ pairs.filter (fun p => p.1 ≠ r ∧ p.2 ≠ r), (x' p.1 - x' p.2) =
      ∏ p ∈ pairs.filter (fun p => p.1 ≠ r ∧ p.2 ≠ r), (x p.1 - x p.2) := by
    apply Finset.prod_congr rfl
    intro p hp; rw [mem_filter] at hp; simp [x', hp.2.1, hp.2.2]
  have hlt1 : ∏ j ∈ Finset.univ.filter (fun j : Fin l => j.val < r.val), (x' j - x' r) =
      ∏ j ∈ Finset.univ.filter (fun j : Fin l => j.val < r.val), (-(x r - 1 - x j)) := by
    apply Finset.prod_congr rfl
    intro j hj; rw [mem_filter] at hj
    have hne' : j ≠ r := fun h => by subst h; omega
    simp only [x', if_neg hne', if_pos rfl]; ring
  have hlt2 : ∏ j ∈ Finset.univ.filter (fun j : Fin l => j.val < r.val), (x j - x r) =
      ∏ j ∈ Finset.univ.filter (fun j : Fin l => j.val < r.val), (-(x r - x j)) := by
    apply Finset.prod_congr rfl; intro j _; ring
  have hgt1 : ∏ j ∈ Finset.univ.filter (fun j : Fin l => r.val < j.val), (x' r - x' j) =
      ∏ j ∈ Finset.univ.filter (fun j : Fin l => r.val < j.val), (x r - 1 - x j) := by
    apply Finset.prod_congr rfl
    intro j hj; rw [mem_filter] at hj
    have hne' : j ≠ r := fun h => by subst h; omega
    simp only [x', if_neg hne', if_pos rfl]
  rw [hsame, hlt1, hlt2, hgt1, Finset.prod_neg, Finset.prod_neg]
  ring

-- Removing a row of length 1 (last row) matches decrementing its shiftCoord from 1 to 0!
lemma phi_remBox_eq {n : ℕ} {lam : List ℕ} (hsh : IsShape lam) (hsum : lam.sum = n + 1)
    {r : Fin lam.length} (hrem : removable lam r.val) :
    phi n (remBox lam r.val) =
    phi (n + 1) lam * ((shiftCoords lam r : ℚ) / ((n + 1 : ℕ) : ℚ)) *
    (∏ j ∈ Finset.univ.erase r, ((shiftCoords lam r : ℚ) - 1 - (shiftCoords lam j : ℚ)) /
      ((shiftCoords lam r : ℚ) - (shiftCoords lam j : ℚ))) := by
  have hsh' := isShape_remBox hsh hrem
  have hsum' : (remBox lam r.val).sum = n := by have := sum_remBox hsh hrem; omega
  have hinj : Function.Injective (fun i : Fin lam.length => (shiftCoords lam i : ℚ)) := by
    intro i j heq
    have hnat : shiftCoords lam i = shiftCoords lam j := Nat.cast_injective heq
    exact (shiftCoords_strictAnti hsh).injective hnat
  have hxr_pos : 1 ≤ shiftCoords lam r := by
    unfold shiftCoords
    have h1 : 1 ≤ lam[r] := hsh.1 _ (List.getElem_mem r.isLt)
    have h2 : r.val < lam.length := r.isLt
    omega
  -- Case split on whether row r had length 1 (erased, length decreases by 1) or length >= 2 (same length)
  by_cases hlen1 : lam[r.val] = 1
  · -- Row r is the LAST row (r.val + 1 = lam.length) and shiftCoords lam r = 1!
    have hnext0 : rowLen lam (r.val + 1) = 0 := by
      have := hrem.2; rw [rowLen_eq_getElem r.isLt, hlen1] at this; omega
    have hlast : r.val + 1 = lam.length := by
      by_contra hne
      have := (rowLen_pos_iff hsh (r.val + 1)).2 (by omega); omega
    have hxr1 : shiftCoords lam r = 1 := by
      unfold shiftCoords; simp only [Fin.getElem_fin, hlen1]; omega
    have hrb_len : (remBox lam r.val).length = lam.length - 1 := by
      unfold remBox
      simp [r.isLt, List.getD, hlen1, List.length_eraseIdx]
    have hrb_get : ∀ i : Fin (remBox lam r.val).length,
        (remBox lam r.val)[i] = lam[i.val]'(by omega) := by
      intro i
      have hi_lt : i.val < r.val := by omega
      have h1 := rowLen_remBox hsh hrem i.val
      rw [rowLen_eq_getElem i.isLt, if_neg (by omega), rowLen_eq_getElem (by omega)] at h1
      exact h1
    have hsc_rel : ∀ i : Fin (remBox lam r.val).length,
        shiftCoords (remBox lam r.val) i + 1 = shiftCoords lam ⟨i.val, by omega⟩ := by
      intro i
      unfold shiftCoords
      simp only [Fin.getElem_fin]
      have hget := hrb_get i
      simp only [Fin.getElem_fin] at hget
      rw [hget]
      have hi : i.val < r.val := by omega
      have hpos : 1 ≤ lam[i.val]'(by omega) := hsh.1 _ (List.getElem_mem (by omega))
      omega
    let l := lam.length
    let x : Fin l → ℚ := fun i => (shiftCoords lam i : ℚ)
    let x' : Fin l → ℚ := fun i => if i = r then x r - 1 else x i
    have hv := vander_ratio x r hinj
    -- Express numerator and denominator of phi n (remBox lam r) in terms of x'!
    have hV_eq :
        (∏ i : Fin l, ∏ j ∈ Finset.univ.filter (fun j : Fin l => i.val < j.val), (x' i - x' j)) =
        (∏ i : Fin (remBox lam r.val).length,
          ∏ j ∈ Finset.univ.filter (fun j : Fin (remBox lam r.val).length => i.val < j.val),
            ((shiftCoords (remBox lam r.val) i : ℚ) - (shiftCoords (remBox lam r.val) j : ℚ))) *
        (∏ i : Fin (remBox lam r.val).length, (shiftCoords lam ⟨i.val, by omega⟩ : ℚ)) := by
      have hr_max : ∀ i : Fin l, i.val ≤ r.val := fun i => by omega
      have hsplit : ∀ i : Fin l,
          Finset.univ.filter (fun j : Fin l => i.val < j.val) =
          if i = r then ∅ else
          insert r (Finset.univ.filter (fun j : Fin l => i.val < j.val ∧ j.val < r.val)) := by
        intro i
        split_ifs with hir
        · have heq : i.val = r.val := congrArg Fin.val hir
          ext j; simp; have := hr_max j; omega
        · ext j; simp only [mem_filter, mem_univ, true_and, mem_insert]
          constructor
          · intro hij
            by_cases hjr : j = r
            · exact Or.inl hjr
            · right; exact ⟨hij, by have : j.val ≠ r.val := fun h => hjr (Fin.ext h); have := hr_max j; omega⟩
          · rintro (hjr | ⟨h1, _⟩)
            · have : i.val ≠ r.val := fun h => hir (Fin.ext h); have := hr_max i; rw [hjr]; omega
            · exact h1
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r)]
      have hlast_prod : (∏ j ∈ Finset.univ.filter (fun j : Fin l => r.val < j.val), (x' r - x' j)) = 1 := by
        rw [hsplit r, if_pos rfl, Finset.prod_empty]
      rw [hlast_prod, one_mul]
      have heq_f : ∀ i : Fin (remBox lam r.val).length,
          (∏ j ∈ Finset.univ.filter (fun j : Fin l => i.val < j.val),
            (x' ⟨i.val, by omega⟩ - x' j)) =
          (shiftCoords lam ⟨i.val, by omega⟩ : ℚ) *
          (∏ j ∈ Finset.univ.filter (fun j : Fin (remBox lam r.val).length => i.val < j.val),
            ((shiftCoords (remBox lam r.val) i : ℚ) - (shiftCoords (remBox lam r.val) j : ℚ))) := by
        intro i
        have hi_ne : (⟨i.val, by omega⟩ : Fin l) ≠ r := by intro h; have := congrArg Fin.val h; dsimp only at this; omega
        rw [hsplit ⟨i.val, by omega⟩, if_neg hi_ne, Finset.prod_insert (by simp)]
        have hxr0 : x' r = 0 := by simp [x', x, hxr1]
        have hxi : x' ⟨i.val, by omega⟩ = (shiftCoords lam ⟨i.val, by omega⟩ : ℚ) := by
          simp [x', x, hi_ne]
        rw [hxi, hxr0, sub_zero]
        congr 1
        symm
        apply Finset.prod_nbij (fun k : Fin (remBox lam r.val).length => (⟨k.val, by omega⟩ : Fin l))
        · intro k hk; simp only [mem_filter, mem_univ, true_and] at hk ⊢; exact ⟨hk, by omega⟩
        · intro k1 _ k2 _ heq; exact Fin.ext (by simpa using congrArg Fin.val heq)
        · intro j hj
          simp only [mem_coe, Set.mem_image, mem_filter, mem_univ, true_and] at hj ⊢
          exact ⟨⟨j.val, by omega⟩, hj.1, Fin.ext rfl⟩
        · intro k hk
          have hk_ne : (⟨k.val, by omega⟩ : Fin l) ≠ r := by
            intro h; have := congrArg Fin.val h; dsimp only at this; omega
          have hsc_i := hsc_rel i
          have hsc_k := hsc_rel k
          simp only [x', x, if_neg hk_ne]
          have hci : (shiftCoords (remBox lam r.val) i : ℚ) + 1 = (shiftCoords lam ⟨i.val, by omega⟩ : ℚ) := by
            exact_mod_cast hsc_i
          have hck : (shiftCoords (remBox lam r.val) k : ℚ) + 1 = (shiftCoords lam ⟨k.val, by omega⟩ : ℚ) := by
            exact_mod_cast hsc_k
          linarith
      have hreidx :
          (∏ i ∈ Finset.univ.erase r, ∏ j ∈ Finset.univ.filter (fun j : Fin l => i.val < j.val), (x' i - x' j)) =
          ∏ i : Fin (remBox lam r.val).length,
            ∏ j ∈ Finset.univ.filter (fun j : Fin l => i.val < j.val), (x' ⟨i.val, by omega⟩ - x' j) := by
        symm
        apply Finset.prod_nbij (fun i : Fin (remBox lam r.val).length => (⟨i.val, by omega⟩ : Fin l))
        · intro i _; rw [mem_erase]; exact ⟨fun h => by have := congrArg Fin.val h; dsimp only at this; omega, mem_univ _⟩
        · intro i1 _ i2 _ heq; exact Fin.ext (by simpa using congrArg Fin.val heq)
        · intro j hj
          simp only [mem_coe, Set.mem_image, mem_erase, mem_univ, and_true] at hj ⊢
          have : j.val ≠ r.val := fun h => hj (Fin.ext h)
          exact ⟨⟨j.val, by omega⟩, trivial, Fin.ext rfl⟩
        · intro _ _; rfl
      rw [hreidx]
      simp_rw [heq_f, Finset.prod_mul_distrib]
      ring
    -- Also relate denominators!
    have hD_eq :
        (∏ i : Fin l, ((shiftCoords lam i).factorial : ℚ)) =
        (∏ i : Fin (remBox lam r.val).length, ((shiftCoords (remBox lam r.val) i).factorial : ℚ)) *
        (∏ i : Fin (remBox lam r.val).length, (shiftCoords lam ⟨i.val, by omega⟩ : ℚ)) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r), hxr1]
      simp only [Nat.factorial_one, Nat.cast_one, one_mul]
      rw [← Finset.prod_mul_distrib]
      symm
      apply Finset.prod_nbij (fun i : Fin (remBox lam r.val).length => (⟨i.val, by omega⟩ : Fin l))
      · intro i _; rw [mem_erase]; exact ⟨fun h => by have := congrArg Fin.val h; dsimp only at this; omega, mem_univ _⟩
      · intro i1 _ i2 _ heq; exact Fin.ext (by simpa using congrArg Fin.val heq)
      · intro j hj
        simp only [mem_coe, Set.mem_image, mem_erase, mem_univ, and_true] at hj ⊢
        have : j.val ≠ r.val := fun h => hj (Fin.ext h)
        exact ⟨⟨j.val, by omega⟩, trivial, Fin.ext rfl⟩
      · intro i _
        have hsc_i := hsc_rel i
        have hfac : (shiftCoords lam ⟨i.val, by omega⟩).factorial =
            shiftCoords lam ⟨i.val, by omega⟩ * (shiftCoords (remBox lam r.val) i).factorial := by
          rw [← hsc_i, Nat.factorial_succ]
        rw [hfac]; push_cast; ring
    have hprod_pos : (∏ i : Fin (remBox lam r.val).length, (shiftCoords lam ⟨i.val, by omega⟩ : ℚ)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro i _
      have : 0 < shiftCoords lam ⟨i.val, by omega⟩ := by
        unfold shiftCoords
        simp only [Fin.getElem_fin]
        have := hsh.1 _ (List.getElem_mem (show i.val < lam.length by omega))
        omega
      exact Nat.cast_ne_zero.2 (by omega)
    have hden_pos : (∏ i : Fin (remBox lam r.val).length, ((shiftCoords (remBox lam r.val) i).factorial : ℚ)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]; intro i _; exact Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have hfac_n : (((n + 1).factorial : ℕ) : ℚ) = ((n + 1 : ℕ) : ℚ) * ((n.factorial : ℕ) : ℚ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hn1_ne : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    unfold phi
    simp only [hsh', hsum', hsh, hsum, and_self, ↓reduceDIte]
    rw [hD_eq, hfac_n, hxr1]
    have hV_sub : (∏ i : Fin (remBox lam r.val).length,
          ∏ j ∈ Finset.univ.filter (fun j : Fin (remBox lam r.val).length => i.val < j.val),
            ((shiftCoords (remBox lam r.val) i : ℚ) - (shiftCoords (remBox lam r.val) j : ℚ))) *
        (∏ i : Fin (remBox lam r.val).length, (shiftCoords lam ⟨i.val, by omega⟩ : ℚ)) =
        (∏ i : Fin l, ∏ j ∈ Finset.univ.filter (fun j : Fin l => i.val < j.val),
          ((shiftCoords lam i : ℚ) - (shiftCoords lam j : ℚ))) *
        (∏ j ∈ Finset.univ.erase r, (((1 : ℕ) : ℚ) - 1 - (shiftCoords lam j : ℚ)) / (((1 : ℕ) : ℚ) - (shiftCoords lam j : ℚ))) := by
      rw [← hV_eq]; simpa only [x', x, hxr1] using hv
    field_simp [hprod_pos, hden_pos, hn1_ne]
    rw [hV_sub]
    simp only [Nat.cast_one, mul_one]
    rfl
  · -- Row r has length >= 2, so (remBox lam r).length = lam.length!
    have hge2 : 2 ≤ lam[r.val] := by
      have := hsh.1 _ (List.getElem_mem r.isLt); omega
    have hrb_len : (remBox lam r.val).length = lam.length := by
      unfold remBox
      have hgt1 : ¬ (lam[r.val] ≤ 1) := by omega
      simp [r.isLt, List.getD, hgt1]
    have hsc_eq : ∀ i : Fin lam.length,
        (shiftCoords (remBox lam r.val) ⟨i.val, by omega⟩ : ℚ) =
        if i = r then (shiftCoords lam r : ℚ) - 1 else (shiftCoords lam i : ℚ) := by
      intro i
      have hrow := rowLen_remBox hsh hrem i.val
      rw [rowLen_eq_getElem (by omega), rowLen_eq_getElem i.isLt] at hrow
      unfold shiftCoords
      simp only [Fin.getElem_fin]
      rw [hrow]
      by_cases hir : i = r
      · subst hir
        simp only [↓reduceIte, rowLen_eq_getElem i.isLt]
        have hlen := hrb_len
        have h1 : lam[i.val] - 1 + (remBox lam i.val).length - 1 - i.val + 1 =
            lam[i.val] + lam.length - 1 - i.val := by omega
        have hq : ((lam[i.val] - 1 + (remBox lam i.val).length - 1 - i.val : ℕ) : ℚ) + 1 =
            ((lam[i.val] + lam.length - 1 - i.val : ℕ) : ℚ) := by exact_mod_cast h1
        linarith
      · have hne : i.val ≠ r.val := fun h => hir (Fin.ext h)
        simp only [hir, hne, ↓reduceIte]
        congr 1; omega
    let l := lam.length
    let x : Fin l → ℚ := fun i => (shiftCoords lam i : ℚ)
    let x' : Fin l → ℚ := fun i => if i = r then x r - 1 else x i
    have hv := vander_ratio x r hinj
    have hV_reidx :
        (∏ i : Fin (remBox lam r.val).length,
          ∏ j ∈ Finset.univ.filter (fun j : Fin (remBox lam r.val).length => i.val < j.val),
            ((shiftCoords (remBox lam r.val) i : ℚ) - (shiftCoords (remBox lam r.val) j : ℚ))) =
        (∏ i : Fin l, ∏ j ∈ Finset.univ.filter (fun j : Fin l => i.val < j.val), (x' i - x' j)) := by
      apply Finset.prod_nbij (fun i : Fin (remBox lam r.val).length => (⟨i.val, by omega⟩ : Fin l))
      · intro _ _; exact mem_univ _
      · intro i1 _ i2 _ heq; exact Fin.ext (by simpa using congrArg Fin.val heq)
      · intro j _; simp only [mem_coe, Set.mem_image, mem_univ, true_and]; exact ⟨⟨j.val, by omega⟩, Fin.ext rfl⟩
      · intro i _
        apply Finset.prod_nbij (fun j : Fin (remBox lam r.val).length => (⟨j.val, by omega⟩ : Fin l))
        · intro j hj; simp at hj ⊢; exact hj
        · intro j1 _ j2 _ heq; exact Fin.ext (by simpa using congrArg Fin.val heq)
        · intro k hk
          simp only [mem_coe, Set.mem_image, mem_filter, mem_univ, true_and] at hk ⊢
          exact ⟨⟨k.val, by omega⟩, hk, Fin.ext rfl⟩
        · intro j _
          have hi := hsc_eq ⟨i.val, by omega⟩
          have hj := hsc_eq ⟨j.val, by omega⟩
          simp only [Fin.eta] at hi hj
          rw [hi, hj]
    have hD_reidx :
        (∏ i : Fin (remBox lam r.val).length, ((shiftCoords (remBox lam r.val) i).factorial : ℚ)) *
        (shiftCoords lam r : ℚ) =
        ∏ i : Fin l, ((shiftCoords lam i).factorial : ℚ) := by
      have hre : (∏ i : Fin (remBox lam r.val).length, ((shiftCoords (remBox lam r.val) i).factorial : ℚ)) =
          ∏ i : Fin l, ((shiftCoords (remBox lam r.val) ⟨i.val, by omega⟩).factorial : ℚ) := by
        apply Finset.prod_nbij (fun i : Fin (remBox lam r.val).length => (⟨i.val, by omega⟩ : Fin l))
        · intro _ _; exact mem_univ _
        · intro i1 _ i2 _ heq; exact Fin.ext (by simpa using congrArg Fin.val heq)
        · intro j _; simp only [mem_coe, Set.mem_image, mem_univ, true_and]; exact ⟨⟨j.val, by omega⟩, Fin.ext rfl⟩
        · intro i _; simp
      rw [hre, ← Finset.mul_prod_erase _ _ (Finset.mem_univ r),
          ← Finset.mul_prod_erase (s := Finset.univ) (f := fun i : Fin l => ((shiftCoords lam i).factorial : ℚ)) (a := r) (Finset.mem_univ r)]
      have hsame : (∏ i ∈ Finset.univ.erase r, ((shiftCoords (remBox lam r.val) ⟨i.val, by omega⟩).factorial : ℚ)) =
          ∏ i ∈ Finset.univ.erase r, ((shiftCoords lam i).factorial : ℚ) := by
        apply Finset.prod_congr rfl
        intro i hi
        rw [mem_erase] at hi
        have hq := hsc_eq i
        rw [if_neg hi.1] at hq
        have hnat : shiftCoords (remBox lam r.val) ⟨i.val, by omega⟩ = shiftCoords lam i :=
          Nat.cast_injective hq
        rw [hnat]
      rw [hsame]
      have hqr := hsc_eq r
      rw [if_pos rfl] at hqr
      have hnat_r : shiftCoords (remBox lam r.val) ⟨r.val, by omega⟩ + 1 = shiftCoords lam r := by
        have hq' : ((shiftCoords (remBox lam r.val) ⟨r.val, by omega⟩ + 1 : ℕ) : ℚ) =
            (shiftCoords lam r : ℚ) := by push_cast; linarith
        exact Nat.cast_injective hq'
      have hfac_r : ((shiftCoords lam r).factorial : ℚ) =
          (shiftCoords lam r : ℚ) * ((shiftCoords (remBox lam r.val) ⟨r.val, by omega⟩).factorial : ℚ) := by
        rw [← hnat_r, Nat.factorial_succ]; push_cast; ring
      rw [hfac_r]; ring
    have hD_pos : (∏ i : Fin (remBox lam r.val).length, ((shiftCoords (remBox lam r.val) i).factorial : ℚ)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]; intro i _; exact Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have hxr_ne : (shiftCoords lam r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hn1_ne : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have hfac_n : (((n + 1).factorial : ℕ) : ℚ) = ((n + 1 : ℕ) : ℚ) * ((n.factorial : ℕ) : ℚ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    unfold phi
    simp only [hsh', hsum', hsh, hsum, and_self, ↓reduceDIte]
    rw [hV_reidx, ← hD_reidx, hfac_n, hv]
    field_simp [hD_pos, hxr_ne, hn1_ne]
    simp only [x]; rfl

-- Young-Frobenius Theorem: (fShape n lam : ℚ) = phi n lam!
lemma fShape_eq_phi : ∀ (n : ℕ) (lam : List ℕ), (fShape n lam : ℚ) = phi n lam := by
  intro n
  induction n with
  | zero =>
    intro lam
    unfold fShape phi
    by_cases hnil : lam = []
    · subst hnil; simp [isShape_nil]
    · simp only [hnil, ↓reduceIte, Nat.cast_zero]
      split_ifs with hc
      · exfalso
        cases lam with
        | nil => exact hnil rfl
        | cons a tl =>
          have := (isShape_cons_iff.1 hc.1).1
          simp at hc; omega
      · rfl
  | succ n ih =>
    intro lam
    by_cases hc : IsShape lam ∧ lam.sum = n + 1
    · obtain ⟨hsh, hsum⟩ := hc
      have hlen_pos : 1 ≤ lam.length := by
        cases lam with
        | nil => simp at hsum
        | cons _ _ => simp
      unfold fShape
      simp only [hsh, hsum, and_self, ↓reduceIte, Nat.cast_sum]
      -- Rewrite each term using ih and phi_remBox_eq!
      have hsum_rem :
          ∑ r ∈ (Finset.range lam.length).filter (removable lam), (fShape n (remBox lam r) : ℚ) =
          ∑ r : Fin lam.length,
            phi (n + 1) lam * ((shiftCoords lam r : ℚ) / ((n + 1 : ℕ) : ℚ)) *
            (∏ j ∈ Finset.univ.erase r,
              ((shiftCoords lam r : ℚ) - 1 - (shiftCoords lam j : ℚ)) /
              ((shiftCoords lam r : ℚ) - (shiftCoords lam j : ℚ))) := by
        -- Reindex range lam.length to Fin lam.length, and show non-removable rows have product = 0!
        have hre : (∑ r ∈ (Finset.range lam.length).filter (removable lam), (fShape n (remBox lam r) : ℚ)) =
            ∑ r ∈ (Finset.univ : Finset (Fin lam.length)).filter (fun r => removable lam r.val),
              (fShape n (remBox lam r.val) : ℚ) := by
          symm
          apply Finset.sum_nbij (fun r : Fin lam.length => r.val)
          · intro r hr; simp only [mem_filter, mem_range, mem_univ, true_and] at hr ⊢; exact ⟨r.isLt, hr⟩
          · intro r1 _ r2 _ h; exact Fin.ext h
          · intro k hk
            simp only [mem_coe, Set.mem_image, mem_filter, mem_range, mem_univ, true_and] at hk ⊢
            exact ⟨⟨k, hk.1⟩, hk.2, rfl⟩
          · intro _ _; rfl
        rw [hre]
        trans (∑ r ∈ (Finset.univ : Finset (Fin lam.length)).filter (fun r => removable lam r.val),
            phi (n + 1) lam * ((shiftCoords lam r : ℚ) / ((n + 1 : ℕ) : ℚ)) *
            (∏ j ∈ Finset.univ.erase r,
              ((shiftCoords lam r : ℚ) - 1 - (shiftCoords lam j : ℚ)) /
              ((shiftCoords lam r : ℚ) - (shiftCoords lam j : ℚ))))
        · apply Finset.sum_congr rfl
          intro r hr
          rw [mem_filter] at hr
          rw [ih, phi_remBox_eq hsh hsum hr.2]
        · apply Finset.sum_subset (Finset.filter_subset _ _)
          intro r _ hnot
          have hnr : ¬ removable lam r.val := fun h => hnot (mem_filter.2 ⟨mem_univ r, h⟩)
          have hnext_eq : rowLen lam (r.val + 1) = rowLen lam r.val := by
            have hle := isShape_step hsh r.val
            have : ¬ (rowLen lam (r.val + 1) < rowLen lam r.val) := fun h => hnr ⟨r.isLt, h⟩
            omega
          have hnext_lt : r.val + 1 < lam.length := by
            rw [← rowLen_pos_iff hsh, hnext_eq, rowLen_pos_iff hsh]; exact r.isLt
          let j0 : Fin lam.length := ⟨r.val + 1, hnext_lt⟩
          have hj0_mem : j0 ∈ Finset.univ.erase r := Finset.mem_erase.2 ⟨by intro h; have := congrArg Fin.val h; dsimp [j0] at this; omega, mem_univ _⟩
          have hzero_fac : (shiftCoords lam r : ℚ) - 1 - (shiftCoords lam j0 : ℚ) = 0 := by
            have hget : lam[j0.val] = lam[r.val] := by
              rw [← rowLen_eq_getElem j0.isLt, ← rowLen_eq_getElem r.isLt]; exact hnext_eq
            have hnat : shiftCoords lam j0 + 1 = shiftCoords lam r := by
              unfold shiftCoords; simp only [Fin.getElem_fin]; rw [hget]; dsimp [j0]
              have := hsh.1 _ (List.getElem_mem r.isLt); omega
            have hq : (shiftCoords lam j0 : ℚ) + 1 = (shiftCoords lam r : ℚ) := by exact_mod_cast hnat
            linarith
          have hprod0 : ∏ j ∈ Finset.univ.erase r,
              ((shiftCoords lam r : ℚ) - 1 - (shiftCoords lam j : ℚ)) /
              ((shiftCoords lam r : ℚ) - (shiftCoords lam j : ℚ)) = 0 := by
            apply Finset.prod_eq_zero hj0_mem
            rw [hzero_fac, zero_div]
          rw [hprod0, mul_zero]
      rw [hsum_rem]
      -- Pull out phi (n+1) lam / (n+1) and apply lagrange_sum_id!
      have hpull :
          ∑ r : Fin lam.length,
            phi (n + 1) lam * ((shiftCoords lam r : ℚ) / ((n + 1 : ℕ) : ℚ)) *
            (∏ j ∈ Finset.univ.erase r,
              ((shiftCoords lam r : ℚ) - 1 - (shiftCoords lam j : ℚ)) /
              ((shiftCoords lam r : ℚ) - (shiftCoords lam j : ℚ))) =
          (phi (n + 1) lam / ((n + 1 : ℕ) : ℚ)) *
          ∑ r : Fin lam.length,
            (shiftCoords lam r : ℚ) *
            (∏ j ∈ Finset.univ.erase r,
              ((shiftCoords lam r : ℚ) - 1 - (shiftCoords lam j : ℚ)) /
              ((shiftCoords lam r : ℚ) - (shiftCoords lam j : ℚ))) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro r _; ring
      rw [hpull]
      have hinj : Function.Injective (fun i : Fin lam.length => (shiftCoords lam i : ℚ)) :=
        fun i j heq => (shiftCoords_strictAnti hsh).injective (Nat.cast_injective heq)
      rw [lagrange_sum_id lam.length hlen_pos _ hinj, sum_shiftCoords hsh, hsum]
      have hn1_ne : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      exact div_mul_cancel₀ _ hn1_ne
    · rw [fShape_eq_zero_of_not_mem hc, Nat.cast_zero]
      unfold phi; rw [dif_neg hc]

-- ============================================================================
-- Part 4: Polynomial Identity Q_m(X) = G_m(X) and Closed Form F(n, k)
-- ============================================================================

noncomputable def P_mu (mu : List ℕ) (m : ℕ) : Polynomial ℚ :=
  C ((fShape m mu : ℚ) / (m.factorial : ℚ)) *
  (∏ j ∈ Finset.Ico mu.length m, (X + C ((j + 1 : ℕ) : ℚ))) *
  (∏ i : Fin mu.length, (X + C (((i.val + 1 : ℕ) : ℚ) - (mu[i] : ℚ))))

lemma fShape_cons_eq_P_mu {m k : ℕ} {mu : List ℕ} (hmu : IsShape mu) (hsum : mu.sum = m)
    (hk : 1 ≤ k) (hle : rowLen mu 0 ≤ k) :
    (fShape (k + m) (k :: mu) : ℚ) = (P_mu mu m).eval (k : ℚ) := by
  have hsh : IsShape (k :: mu) := isShape_cons_iff.2 ⟨by omega, hmu, hle⟩
  have hsum_c : (k :: mu).sum = k + m := by simp [hsum]
  rw [fShape_eq_phi (k + m) (k :: mu)]
  unfold P_mu
  rw [fShape_eq_phi m mu]
  unfold phi
  simp only [hsh, hsum_c, hmu, hsum, and_self, ↓reduceDIte, Polynomial.eval_mul,
             Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X]
  -- Compare phi (k + m) (k :: mu) and phi m mu!
  have hlen_le : mu.length ≤ m := by rw [← hsum]; exact length_le_sum hmu
  -- shiftCoords (k :: mu) 0 = k + mu.length, and shiftCoords (k :: mu) (i.succ) = shiftCoords mu i!
  have hsc0 : shiftCoords (k :: mu) 0 = k + mu.length := by
    unfold shiftCoords; simp
  have hsc_succ : ∀ i : Fin mu.length,
      shiftCoords (k :: mu) ⟨i.val + 1, by simp⟩ = shiftCoords mu i := by
    intro i; unfold shiftCoords; simp only [List.length_cons, Fin.getElem_fin, List.getElem_cons_succ]; omega
  -- Split double product for (k :: mu) into i = 0 and i = i' + 1!
  have hV_split :
      (∏ i : Fin (k :: mu).length,
        ∏ j ∈ Finset.univ.filter (fun j : Fin (k :: mu).length => i.val < j.val),
          ((shiftCoords (k :: mu) i : ℚ) - (shiftCoords (k :: mu) j : ℚ))) =
      (∏ j : Fin mu.length, ((k : ℚ) + ((j.val + 1 : ℕ) : ℚ) - (mu[j] : ℚ))) *
      (∏ i : Fin mu.length,
        ∏ j ∈ Finset.univ.filter (fun j : Fin mu.length => i.val < j.val),
          ((shiftCoords mu i : ℚ) - (shiftCoords mu j : ℚ))) := by
    change (∏ i : Fin (mu.length + 1),
        ∏ j ∈ Finset.univ.filter (fun j : Fin (k :: mu).length => i.val < j.val),
          ((shiftCoords (k :: mu) i : ℚ) - (shiftCoords (k :: mu) j : ℚ))) = _
    rw [Fin.prod_univ_succ]
    apply congrArg₂ (· * ·)
    · -- i = 0 factor
      symm
      apply Finset.prod_nbij (fun j : Fin mu.length => (⟨j.val + 1, by simp⟩ : Fin (k :: mu).length))
      · intro j _; simp only [mem_filter, mem_univ, true_and]; exact Nat.succ_pos _
      · intro j1 _ j2 _ heq; have := congrArg Fin.val heq; dsimp only at this; exact Fin.ext (by omega)
      · intro j hj
        simp only [mem_coe, Set.mem_image, mem_filter, mem_univ, true_and] at hj ⊢
        have hjlt : j.val - 1 < mu.length := by have := j.isLt; simp at this; omega
        exact ⟨⟨j.val - 1, hjlt⟩, Fin.ext (by dsimp only; omega)⟩
      · intro j _
        rw [hsc0, hsc_succ j]
        unfold shiftCoords
        have hlt : j.val < mu.length := j.isLt
        have h1 : (mu[j.val]'hlt + mu.length - 1 - j.val : ℕ) + (j.val + 1) =
            mu[j.val]'hlt + mu.length := by omega
        have hq : ((mu[j.val]'hlt + mu.length - 1 - j.val : ℕ) : ℚ) + ((j.val + 1 : ℕ) : ℚ) =
            (mu[j.val]'hlt : ℚ) + (mu.length : ℚ) := by exact_mod_cast h1
        simp only [Fin.getElem_fin] at hq ⊢
        push_cast at hq ⊢; linarith
    · -- i = i' + 1 factors
      apply Finset.prod_congr rfl
      intro i _
      symm
      apply Finset.prod_nbij (fun j : Fin mu.length => (⟨j.val + 1, by simp⟩ : Fin (k :: mu).length))
      · intro j hj; simp at hj ⊢; omega
      · intro j1 _ j2 _ heq; have := congrArg Fin.val heq; dsimp only at this; exact Fin.ext (by omega)
      · intro j hj
        simp only [mem_coe, Set.mem_image, mem_filter, mem_univ, true_and, Fin.val_succ] at hj ⊢
        have hjlt : j.val - 1 < mu.length := by have := j.isLt; simp at this; omega
        exact ⟨⟨j.val - 1, hjlt⟩, by dsimp only; omega, Fin.ext (by dsimp only; omega)⟩
      · intro j _
        exact congrArg₂ (· - ·) (by exact_mod_cast (hsc_succ i).symm) (by exact_mod_cast (hsc_succ j).symm)
  -- Split denominator for (k :: mu)
  have hD_split :
      (∏ i : Fin (k :: mu).length, ((shiftCoords (k :: mu) i).factorial : ℚ)) =
      (((k + mu.length).factorial : ℕ) : ℚ) *
      (∏ i : Fin mu.length, ((shiftCoords mu i).factorial : ℚ)) := by
    change (∏ i : Fin (mu.length + 1), ((shiftCoords (k :: mu) i).factorial : ℚ)) = _
    rw [Fin.prod_univ_succ]
    apply congrArg₂ (· * ·)
    · exact congrArg (fun x : ℕ => (x.factorial : ℚ)) hsc0
    · apply Finset.prod_congr rfl
      intro i _
      exact congrArg (fun x : ℕ => (x.factorial : ℚ)) (hsc_succ i)
  -- Factorial ratio: (k + m)! / (k + mu.length)! = ∏ j ∈ Ico mu.length m, (k + j + 1)
  have hfac_ratio :
      (((k + m).factorial : ℕ) : ℚ) =
      (((k + mu.length).factorial : ℕ) : ℚ) *
      ∏ j ∈ Finset.Ico mu.length m, ((k : ℚ) + ((j + 1 : ℕ) : ℚ)) := by
    have hnat : (k + m).factorial = (k + mu.length).factorial * ∏ j ∈ Finset.Ico mu.length m, (k + j + 1) := by
      clear hsh hsum_c hV_split hD_split hsc0 hsc_succ hmu hsum hle
      induction m with
      | zero =>
        have : mu.length = 0 := by omega
        simp [this]
      | succ m ih =>
        by_cases heq : mu.length = m + 1
        · simp [heq]
        · have hle' : mu.length ≤ m := by omega
          rw [Finset.prod_Ico_succ_top hle', ← mul_assoc, ← ih hle',
              show k + (m + 1) = (k + m) + 1 by omega, Nat.factorial_succ]
          ring
    have hq : (((k + m).factorial : ℕ) : ℚ) =
        (((k + mu.length).factorial : ℕ) : ℚ) *
        ∏ j ∈ Finset.Ico mu.length m, (((k + j + 1 : ℕ) : ℚ)) := by
      rw [← Nat.cast_prod, ← Nat.cast_mul, hnat]
    rw [hq]
    congr 1
    apply Finset.prod_congr rfl
    intro j _; push_cast; ring
  rw [hV_split, hD_split, hfac_ratio]
  have hne1 : (((k + mu.length).factorial : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hne2 : ((m.factorial : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hne3 : (∏ i : Fin mu.length, ((shiftCoords mu i).factorial : ℚ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hprod_eq : (∏ i : Fin mu.length, ((k : ℚ) + (((i.val + 1 : ℕ) : ℚ) - (mu[i] : ℚ)))) =
      (∏ j : Fin mu.length, ((k : ℚ) + ((j.val + 1 : ℕ) : ℚ) - (mu[j] : ℚ))) := by
    apply Finset.prod_congr rfl; intro i _; ring
  rw [hprod_eq]
  field_simp [hne1, hne2, hne3]

noncomputable def Q_poly (m : ℕ) : Polynomial ℚ :=
  ∑ mu ∈ Part m, (P_mu mu m)^2

lemma Q_poly_eval_eq_aShape {m k : ℕ} (hk : 1 ≤ k) (hmk : m ≤ k + 1) :
    (Q_poly m).eval (k : ℚ) = (aShape (k + m) k : ℚ) := by
  unfold Q_poly
  rw [Polynomial.eval_finsetSum]
  by_cases hle : m ≤ k
  · rw [aShape_eq_sum_fRow hk]
    have hsub : k + m - k = m := by omega
    rw [hsub]
    apply Finset.sum_congr rfl
    intro mu hmu
    obtain ⟨hsh, hsum⟩ := mem_Part.1 hmu
    have hrl : rowLen mu 0 ≤ k := by have := rowLen_le_sum (lam := mu) 0; omega
    rw [Polynomial.eval_pow, ← fShape_cons_eq_P_mu hsh hsum hk hrl]
    simp [fRow, fVec, hsh, hrl, show mu.sum + k = k + m by omega, show k ≠ 0 by omega]
  · -- Boundary m = k + 1: ONLY mu = [k + 1] has rowLen mu 0 > k, and P_mu [k+1] (k+1) k = 0!
    have hmeq : m = k + 1 := by omega
    subst hmeq
    have h1 : (aShape (k + (k + 1)) k : ℚ) =
        ∑ mu ∈ (Part (k + 1)).filter (fun mu => rowLen mu 0 ≤ k), (fShape (k + (k + 1)) (k :: mu) : ℚ)^2 := by
      unfold aShape
      rw [Nat.cast_sum]
      symm
      apply Finset.sum_nbij (fun mu => k :: mu)
      · intro mu hmu
        rw [mem_filter, mem_Part] at hmu ⊢
        refine ⟨⟨isShape_cons_iff.2 ⟨by omega, hmu.1.1, hmu.2⟩, by simp [hmu.1.2]⟩, by simp [rowLen]⟩
      · intro m1 _ m2 _ heq; exact List.tail_eq_of_cons_eq heq
      · intro lam hlam
        simp only [mem_coe, Set.mem_image, mem_filter, mem_Part] at hlam ⊢
        cases lam with
        | nil => simp [rowLen] at hlam
        | cons a tl =>
          simp only [rowLen, List.getD_cons_zero] at hlam
          rcases hlam with ⟨⟨hsh, hsum⟩, rfl⟩
          have ha := isShape_cons_iff.1 hsh
          refine ⟨tl, ⟨⟨ha.2.1, by simp at hsum; omega⟩, ha.2.2⟩, rfl⟩
      · intro _ _; simp
    rw [h1]
    symm
    trans (∑ mu ∈ (Part (k + 1)).filter (fun mu => rowLen mu 0 ≤ k), (P_mu mu (k + 1) ^ 2).eval (k : ℚ))
    · apply Finset.sum_congr rfl
      intro mu hmu
      rw [mem_filter, mem_Part] at hmu
      rw [Polynomial.eval_pow, ← fShape_cons_eq_P_mu hmu.1.1 hmu.1.2 hk hmu.2]
    · apply Finset.sum_subset (Finset.filter_subset _ _)
      intro mu hmu hnot
      rw [mem_Part] at hmu
      have hgt : k < rowLen mu 0 := by
        by_contra hle'; exact hnot (mem_filter.2 ⟨mem_Part.2 hmu, by omega⟩)
      have hle_sum := rowLen_le_sum (lam := mu) 0
      have hrow0 : rowLen mu 0 = k + 1 := by omega
      have hlen_pos : 0 < mu.length := (rowLen_pos_iff hmu.1 0).1 (by omega)
      have hmu0 : mu[0] = k + 1 := by rw [← rowLen_eq_getElem hlen_pos]; exact hrow0
      rw [Polynomial.eval_pow]
      have hev0 : (P_mu mu (k + 1)).eval (k : ℚ) = 0 := by
        unfold P_mu
        simp only [Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_add,
                   Polynomial.eval_X, Polynomial.eval_C]
        have hprod0 : (∏ i : Fin mu.length, ((k : ℚ) + (((i.val + 1 : ℕ) : ℚ) - (mu[i] : ℚ)))) = 0 := by
          apply Finset.prod_eq_zero (Finset.mem_univ (⟨0, hlen_pos⟩ : Fin mu.length))
          simp [hmu0]
        rw [hprod0, mul_zero]
      rw [hev0, zero_pow (by norm_num)]

lemma Q_poly_eval_neg (m : ℕ) : (Q_poly m).eval (-(m : ℚ)) = 1 := by
  unfold Q_poly
  rw [Polynomial.eval_finsetSum]
  let col : List ℕ := List.replicate m 1
  have hcol_sh : IsShape col := by
    refine ⟨fun x hx => by simp [col] at hx; omega, fun r _ => ?_⟩
    by_cases hr : r + 1 < m
    · rw [rowLen_eq_getElem (by simp [col]; exact hr), rowLen_eq_getElem (by simp [col]; omega)]
      simp [col]
    · rw [rowLen_eq_zero_of_ge (by simp [col]; omega)]; exact Nat.zero_le _
  have hcol_sum : col.sum = m := by simp [col]
  have hcol_mem : col ∈ Part m := mem_Part.2 ⟨hcol_sh, hcol_sum⟩
  rw [Finset.sum_eq_single col]
  · -- Evaluate (P_mu col m).eval (-m)^2 = 1
    have hfcol_all : ∀ m' : ℕ, fShape m' (List.replicate m' 1) = 1 := by
      intro m'
      induction m' with
      | zero => rfl
      | succ m' ih =>
        unfold fShape
        have hsh : IsShape (List.replicate (m' + 1) 1) := by
          refine ⟨fun x hx => by simp at hx; omega, fun r _ => ?_⟩
          by_cases hr : r + 1 < m' + 1
          · rw [rowLen_eq_getElem (by simp; omega), rowLen_eq_getElem (by simp; omega)]; simp
          · rw [rowLen_eq_zero_of_ge (by simp; omega)]; exact Nat.zero_le _
        have hsum : (List.replicate (m' + 1) 1).sum = m' + 1 := by simp
        simp only [hsh, hsum, and_self, ↓reduceIte, List.length_replicate]
        have hfilt : (Finset.range (m' + 1)).filter (removable (List.replicate (m' + 1) 1)) = {m'} := by
          ext r
          simp only [mem_filter, mem_range, mem_singleton, removable, List.length_replicate]
          constructor
          · rintro ⟨hr, _, hlt⟩
            by_contra hne
            have h1 : rowLen (List.replicate (m' + 1) 1) (r + 1) = 1 := by
              rw [rowLen_eq_getElem (by simp; omega)]; simp
            have h2 : rowLen (List.replicate (m' + 1) 1) r = 1 := by
              rw [rowLen_eq_getElem (by simp; omega)]; simp
            omega
          · rintro rfl
            refine ⟨by omega, by omega, ?_⟩
            rw [rowLen_eq_zero_of_ge (by simp), rowLen_eq_getElem (by simp)]; simp
        rw [hfilt, Finset.sum_singleton]
        have hrb : remBox (List.replicate (m' + 1) 1) m' = List.replicate m' 1 := by
          have hrem : removable (List.replicate (m' + 1) 1) m' := by
            refine ⟨by simp, ?_⟩
            rw [rowLen_eq_zero_of_ge (by simp), rowLen_eq_getElem (by simp)]; simp
          have hsh' : IsShape (List.replicate m' 1) := by
            refine ⟨fun x hx => by simp at hx; omega, fun r _ => ?_⟩
            by_cases hr : r + 1 < m'
            · rw [rowLen_eq_getElem (by simp; exact hr), rowLen_eq_getElem (by simp; omega)]; simp
            · rw [rowLen_eq_zero_of_ge (by simp; omega)]; exact Nat.zero_le _
          apply shape_ext (isShape_remBox hsh hrem) hsh'
          intro j
          rw [rowLen_remBox hsh hrem j]
          by_cases hj : j < m'
          · rw [if_neg (by omega), rowLen_eq_getElem (by simp; omega), rowLen_eq_getElem (by simp; exact hj)]; simp
          · by_cases hjeq : j = m'
            · subst hjeq; rw [if_pos rfl, rowLen_eq_getElem (by simp), rowLen_eq_zero_of_ge (by simp)]; simp
            · rw [if_neg hjeq, rowLen_eq_zero_of_ge (by simp; omega), rowLen_eq_zero_of_ge (by simp; omega)]
        rw [hrb]; exact ih
    have hfcol : fShape m col = 1 := hfcol_all m
    rw [Polynomial.eval_pow]
    unfold P_mu
    rw [hfcol]
    simp only [col, Nat.cast_one, List.length_replicate, Finset.Ico_self, Finset.prod_empty,
               mul_one, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
               Polynomial.eval_add, Polynomial.eval_X, Fin.getElem_fin, List.getElem_replicate]
    have hprod_idx :
        (∏ x : Fin (List.replicate m 1).length, (-(m : ℚ) + (((x.val + 1 : ℕ) : ℚ) - 1))) =
        (∏ i : Fin m, (-(m : ℚ) + (((i.val + 1 : ℕ) : ℚ) - 1))) := by
      apply Finset.prod_nbij (fun x : Fin (List.replicate m 1).length => (⟨x.val, by simpa using x.isLt⟩ : Fin m))
      · intro _ _; exact mem_univ _
      · intro x1 _ x2 _ heq; exact Fin.ext (by simpa using congrArg Fin.val heq)
      · intro i _
        simp only [mem_coe, Set.mem_image, mem_univ, true_and]
        exact ⟨⟨i.val, by simp⟩, Fin.ext rfl⟩
      · intro _ _; rfl
    have hprod : (∏ i : Fin m, (-(m : ℚ) + (((i.val + 1 : ℕ) : ℚ) - 1))) = (-1 : ℚ)^m * (m.factorial : ℚ) := by
      have h1 : ∀ i : Fin m, -(m : ℚ) + (((i.val + 1 : ℕ) : ℚ) - 1) = -((m - i.val : ℕ) : ℚ) := by
        intro i; have := i.isLt; push_cast [Nat.cast_sub (le_of_lt this)]; ring
      simp_rw [h1, Finset.prod_neg]
      simp only [Finset.card_fin]
      congr 1
      rw [← Nat.cast_prod]
      congr 1
      have hbij : ∏ i : Fin m, (m - i.val) = ∏ k ∈ Finset.range m, (k + 1) := by
        apply Finset.prod_nbij (fun i : Fin m => m - 1 - i.val)
        · intro i _; rw [mem_range]; omega
        · intro i1 _ i2 _ heq; dsimp only at heq; ext; omega
        · intro k hk
          simp only [mem_coe, Set.mem_image, mem_range, mem_univ, true_and] at hk ⊢
          exact ⟨⟨m - 1 - k, by omega⟩, by dsimp only; omega⟩
        · intro i _; have := i.isLt; omega
      rw [hbij]
      exact Finset.prod_range_add_one_eq_factorial m
    rw [hprod_idx]
    rw [hprod]
    have hne : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m)
    have hsq : ((-1 : ℚ)^m)^2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    calc (1 / (m.factorial : ℚ) * ((-1 : ℚ)^m * (m.factorial : ℚ)))^2
        = ((-1 : ℚ)^m)^2 := by field_simp [hne]
      _ = 1 := hsq
  · -- Any mu != col has mu.length < m, so j = m - 1 is in Ico mu.length m, making factor (-m + m) = 0!
    intro mu hmu hne
    obtain ⟨hsh, hsum⟩ := mem_Part.1 hmu
    have hlen_lt : mu.length < m := by
      have hle := length_le_sum hsh
      rw [hsum] at hle
      by_contra hge
      have hlen_eq : mu.length = m := by omega
      apply hne
      apply List.ext_getElem (by simp [col, hlen_eq])
      intro i hi1 hi2
      simp only [col, List.getElem_replicate]
      by_contra hne1
      have hgt1 : 2 ≤ mu[i] := by have := hsh.1 _ (List.getElem_mem hi1); omega
      have hsum_ge : mu.length + 1 ≤ mu.sum := by
        have hlist : ∀ (l : List ℕ) (idx : ℕ), (∀ x ∈ l, 1 ≤ x) → (hi : idx < l.length) →
            2 ≤ l[idx] → l.length + 1 ≤ l.sum := by
          intro l
          induction l with
          | nil => intro _ _ hi; simp at hi
          | cons a tl ih =>
            intro idx hall hi h2
            cases idx with
            | zero =>
              have htl : tl.length ≤ tl.sum := by
                clear ih h2 hi
                induction tl with
                | nil => simp
                | cons b rest ihr =>
                  have hb : 1 ≤ b := hall b (by simp)
                  have := ihr (fun x hx => hall x (by simp only [List.mem_cons] at hx ⊢; tauto))
                  simp; omega
              simp at h2 ⊢; omega
            | succ idx' =>
              have ha : 1 ≤ a := hall a (by simp)
              have := ih idx' (fun x hx => hall x (by simp [hx])) (by simp at hi; omega) (by simpa using h2)
              simp; omega
        exact hlist mu i (fun x hx => hsh.1 x hx) hi1 hgt1
      omega
    rw [Polynomial.eval_pow]
    have hev0 : (P_mu mu m).eval (-(m : ℚ)) = 0 := by
      unfold P_mu
      simp only [Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_add,
                 Polynomial.eval_X, Polynomial.eval_C]
      have hm_mem : m - 1 ∈ Finset.Ico mu.length m := Finset.mem_Ico.2 ⟨by omega, by omega⟩
      have hprod0 : (∏ j ∈ Finset.Ico mu.length m, (-(m : ℚ) + ((j + 1 : ℕ) : ℚ))) = 0 := by
        apply Finset.prod_eq_zero hm_mem
        have : m - 1 + 1 = m := by omega
        rw [this]; ring
      rw [hprod0, mul_zero, zero_mul]
    rw [hev0, zero_pow (by norm_num)]
  · intro h; exact absurd hcol_mem h

-- Closed-form sequence F_rat(n, k) and polynomial G_poly(m)
def A_rat (n j : ℕ) : ℚ :=
  if j ≤ n then
    ((n.choose j : ℚ)^2) * ((n - j).factorial : ℚ)
  else 0

def B_rat (j k : ℕ) : ℚ :=
  if k ≤ j then
    if j = 0 then 1 else (-1 : ℚ)^(j - k) * ((2 * j - 1).choose (j - k) : ℚ)
  else 0

def F_rat (n k : ℕ) : ℚ :=
  ∑ j ∈ Finset.Icc k n, A_rat n j * B_rat j k

lemma A_rat_fac {n j : ℕ} (h : j ≤ n) :
    A_rat n j = ((n.factorial : ℚ)^2) / (((n - j).factorial : ℚ) * ((j.factorial : ℚ)^2)) := by
  unfold A_rat
  rw [if_pos h]
  have hc : (n.choose j : ℚ) * ((j.factorial : ℚ) * ((n - j).factorial : ℚ)) = (n.factorial : ℚ) := by
    have hnat : n.choose j * (j.factorial * (n - j).factorial) = n.factorial := by
      rw [← mul_assoc]; exact Nat.choose_mul_factorial_mul_factorial h
    exact_mod_cast hnat
  have h1 : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero j)
  have h2 : ((n - j).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero (n - j))
  rw [eq_div_iff (mul_ne_zero h2 (pow_ne_zero 2 h1))]
  calc (n.choose j : ℚ)^2 * ((n - j).factorial : ℚ) * (((n - j).factorial : ℚ) * (j.factorial : ℚ)^2)
      = ((n.choose j : ℚ) * ((j.factorial : ℚ) * ((n - j).factorial : ℚ)))^2 := by ring
    _ = (n.factorial : ℚ)^2 := by rw [hc]

lemma A_rat_step_mul (n j : ℕ) (h : j ≤ n) :
    ((n + 1 - j : ℕ) : ℚ) * A_rat (n + 1) j = ((n + 1 : ℕ) : ℚ)^2 * A_rat n j := by
  rw [A_rat_fac (by omega), A_rat_fac h]
  have hfac1 : (((n + 1).factorial : ℕ) : ℚ) = ((n + 1 : ℕ) : ℚ) * (n.factorial : ℚ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hfac2 : (((n + 1 - j).factorial : ℕ) : ℚ) = ((n + 1 - j : ℕ) : ℚ) * ((n - j).factorial : ℚ) := by
    rw [show n + 1 - j = (n - j) + 1 by omega, Nat.factorial_succ]; push_cast; ring
  have h1 : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero j)
  have h2 : ((n - j).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero (n - j))
  have h3 : ((n + 1 - j : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [hfac1, hfac2]
  field_simp [h1, h2, h3]

lemma A_rat_R1_id (n j : ℕ) (hn : 1 ≤ n) (hj1 : 1 ≤ j) (hjn : j ≤ n + 1) :
    A_rat (n + 1) j + (n : ℚ)^2 * A_rat (n - 1) j - (2 * (n : ℚ) + 1) * A_rat n j =
    A_rat n (j - 1) := by
  by_cases hjeq : j = n + 1
  · subst hjeq
    simp [A_rat, show ¬ (n + 1 ≤ n - 1) by omega, show ¬ (n + 1 ≤ n) by omega]
  by_cases hjeqn : j = n
  · subst j
    have h1 : A_rat (n + 1) n = ((n + 1 : ℕ) : ℚ)^2 := by
      unfold A_rat; simp [Nat.choose_succ_self_right]
    have h2 : A_rat (n - 1) n = 0 := by unfold A_rat; rw [if_neg (by omega)]
    have h3 : A_rat n n = 1 := by unfold A_rat; simp
    have h4 : A_rat n (n - 1) = (n : ℚ)^2 := by
      unfold A_rat
      have : n - (n - 1) = 1 := by omega
      rw [if_pos (by omega), this, Nat.factorial_one, Nat.cast_one, mul_one]
      have hc : n.choose (n - 1) = n := by
        cases n with | zero => omega | succ m => simp [Nat.choose_succ_self_right]
      rw [hc]
    rw [h1, h2, h3, h4]; push_cast; ring
  -- Main case: 1 <= j <= n - 1
  have hj_le_nm1 : j ≤ n - 1 := by omega
  rw [A_rat_fac (by omega), A_rat_fac hj_le_nm1, A_rat_fac (by omega), A_rat_fac (by omega)]
  have hfac_n1 : (((n + 1).factorial : ℕ) : ℚ) = ((n + 1 : ℕ) : ℚ) * (n.factorial : ℚ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hfac_n : (n.factorial : ℚ) = (n : ℚ) * ((n - 1).factorial : ℚ) := by
    cases n with | zero => omega | succ m => rw [Nat.factorial_succ]; push_cast; ring
  have hfac_j : (j.factorial : ℚ) = (j : ℚ) * ((j - 1).factorial : ℚ) := by
    cases j with | zero => omega | succ m => rw [Nat.factorial_succ]; push_cast; ring
  have hfac_nj1 : (((n + 1 - j).factorial : ℕ) : ℚ) =
      ((n + 1 - j : ℕ) : ℚ) * ((n - j).factorial : ℚ) := by
    rw [show n + 1 - j = (n - j) + 1 by omega, Nat.factorial_succ]; push_cast; ring
  have hfac_nj : ((n - j).factorial : ℚ) =
      ((n - j : ℕ) : ℚ) * ((n - 1 - j).factorial : ℚ) := by
    rw [show n - j = (n - 1 - j) + 1 by omega, Nat.factorial_succ]; push_cast; ring
  have hfac_njm1 : ((n - (j - 1)).factorial : ℚ) =
      ((n + 1 - j : ℕ) : ℚ) * ((n - j).factorial : ℚ) := by
    rw [show n - (j - 1) = n + 1 - j by omega]; exact hfac_nj1
  have hq1 : ((n + 1 - j : ℕ) : ℚ) = (n : ℚ) + 1 - (j : ℚ) := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hq2 : ((n - j : ℕ) : ℚ) = (n : ℚ) - (j : ℚ) := Nat.cast_sub (by omega)
  have hne1 : ((j - 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hne2 : ((n - 1 - j).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hne3 : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hne4 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hne5 : (n : ℚ) - (j : ℚ) ≠ 0 := by rw [← hq2]; exact Nat.cast_ne_zero.2 (by omega)
  have hne6 : (n : ℚ) + 1 - (j : ℚ) ≠ 0 := by rw [← hq1]; exact Nat.cast_ne_zero.2 (by omega)
  rw [hfac_n1, hfac_nj1, hfac_njm1, hfac_nj, hfac_j, hfac_n, hq1, hq2]
  field_simp [hne1, hne2, hne3, hne4, hne5, hne6]
  push_cast; ring

lemma B_rat_R1_id (j k : ℕ) (hj : 1 ≤ j) (hk : 1 ≤ k) :
    B_rat (j + 1) k = B_rat j (k + 1) - 2 * B_rat j k + B_rat j (k - 1) := by
  by_cases hkj : k ≤ j
  · by_cases hkeq : k = j
    · subst hkeq
      unfold B_rat
      simp only [show k ≤ k + 1 by omega, show ¬ (k + 1 ≤ k) by omega, le_rfl,
                 show k - 1 ≤ k by omega, ↓reduceIte, show k + 1 ≠ 0 by omega,
                 show k ≠ 0 by omega, Nat.sub_self, pow_zero, Nat.choose_zero_right, one_mul,
                 show k + 1 - k = 1 by omega, show k - (k - 1) = 1 by omega, pow_one,
                 Nat.choose_one_right]
      have h1 : (2 * (k + 1) - 1 : ℕ) = 2 * k + 1 := by omega
      have h2 : (2 * k - 1 : ℕ) + 2 = 2 * k + 1 := by omega
      rw [h1]
      have hq : ((2 * k - 1 : ℕ) : ℚ) + 2 = 2 * (k : ℚ) + 1 := by
        have : ((2 * k - 1 : ℕ) : ℚ) + 2 = ((2 * k + 1 : ℕ) : ℚ) := by exact_mod_cast h2
        push_cast at this; linarith
      push_cast; linarith
    · -- k < j
      unfold B_rat
      simp only [show k ≤ j + 1 by omega, show k + 1 ≤ j by omega, hkj, show k - 1 ≤ j by omega,
                 ↓reduceIte, show j + 1 ≠ 0 by omega, show j ≠ 0 by omega]
      set r := j - k with hr_def
      have hr1 : 1 ≤ r := by omega
      have hs1 : j + 1 - k = r + 1 := by omega
      have hs2 : j - (k + 1) = r - 1 := by omega
      have hs3 : j - (k - 1) = r + 1 := by omega
      have h2j : 2 * (j + 1) - 1 = (2 * j - 1) + 2 := by omega
      rw [hs1, hs2, hs3, h2j]
      have hpas : ((2 * j - 1) + 2).choose (r + 1) =
          (2 * j - 1).choose (r - 1) + 2 * (2 * j - 1).choose r + (2 * j - 1).choose (r + 1) := by
        have h1 := Nat.choose_succ_succ ((2 * j - 1) + 1) r
        have h2 := Nat.choose_succ_succ (2 * j - 1) r
        have h3 := Nat.choose_succ_succ (2 * j - 1) (r - 1)
        simp only [Nat.succ_eq_add_one, show r - 1 + 1 = r by omega] at h1 h2 h3
        have h4 : (2 * j - 1) + 2 = ((2 * j - 1) + 1) + 1 := by omega
        rw [h4]; omega
      rw [hpas]
      have hp1 : (-1 : ℚ)^(r + 1) = -((-1 : ℚ)^r) := by rw [pow_succ]; ring
      have hp2 : (-1 : ℚ)^(r - 1) = -((-1 : ℚ)^r) := by
        have := congrArg (fun t => t * (-1 : ℚ)) (show (-1 : ℚ)^(r - 1) * (-1 : ℚ) = (-1 : ℚ)^r by
          rw [← pow_succ, show r - 1 + 1 = r by omega])
        linarith
      rw [hp1, hp2]; push_cast; ring
  · by_cases hkeq : k = j + 1
    · subst hkeq
      unfold B_rat
      simp [show ¬ (j + 1 ≤ j) by omega, show ¬ (j + 2 ≤ j) by omega,
            show j + 1 - 1 = j by omega, show j ≠ 0 by omega]
    · unfold B_rat
      simp [show ¬ (k ≤ j + 1) by omega, show ¬ (k + 1 ≤ j) by omega,
            show ¬ (k ≤ j) by omega, show ¬ (k - 1 ≤ j) by omega]

lemma B_rat_R2_id (j k : ℕ) (hj : 1 ≤ j) (hk : 1 ≤ k) :
    ((j : ℚ) - (k : ℚ)) * B_rat j k + ((j : ℚ) + (k : ℚ)) * B_rat j (k + 1) = 0 := by
  by_cases hkj : k + 1 ≤ j
  · unfold B_rat
    simp only [show k ≤ j by omega, hkj, show j ≠ 0 by omega, ↓reduceIte]
    set r := j - k with hr_def
    have hr1 : 1 ≤ r := by omega
    have hs : j - (k + 1) = r - 1 := by omega
    rw [hs]
    have hchoose : r * (2 * j - 1).choose r = (j + k) * (2 * j - 1).choose (r - 1) := by
      have h1 : r - 1 + 1 = r := by omega
      have h2 : 2 * j - 1 - (r - 1) = j + k := by omega
      have hf1 := Nat.choose_mul_factorial_mul_factorial (show r ≤ 2 * j - 1 by omega)
      have hf2 := Nat.choose_mul_factorial_mul_factorial (show r - 1 ≤ 2 * j - 1 by omega)
      have hfr : r.factorial = r * (r - 1).factorial := by
        rw [← h1, Nat.factorial_succ, h1]
      have hfm : (2 * j - 1 - (r - 1)).factorial = (j + k) * (2 * j - 1 - r).factorial := by
        rw [h2, show j + k = (2 * j - 1 - r) + 1 by omega, Nat.factorial_succ]
      rw [hfr] at hf1
      rw [hfm] at hf2
      have hpos : 0 < (r - 1).factorial * (2 * j - 1 - r).factorial :=
        Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
      have hmul : (r * (2 * j - 1).choose r) * ((r - 1).factorial * (2 * j - 1 - r).factorial) =
          ((j + k) * (2 * j - 1).choose (r - 1)) * ((r - 1).factorial * (2 * j - 1 - r).factorial) := by
        calc _ = (2 * j - 1).choose r * (r * (r - 1).factorial) * (2 * j - 1 - r).factorial := by ring
          _ = (2 * j - 1).factorial := hf1
          _ = (2 * j - 1).choose (r - 1) * (r - 1).factorial * ((j + k) * (2 * j - 1 - r).factorial) := hf2.symm
          _ = _ := by ring
      exact Nat.eq_of_mul_eq_mul_right hpos hmul
    have hq : ((r : ℕ) : ℚ) * ((2 * j - 1).choose r : ℚ) =
        (((j + k : ℕ) : ℚ)) * ((2 * j - 1).choose (r - 1) : ℚ) := by exact_mod_cast hchoose
    have hrq : ((r : ℕ) : ℚ) = (j : ℚ) - (k : ℚ) := Nat.cast_sub (by omega)
    have hpow : (-1 : ℚ)^r = -((-1 : ℚ)^(r - 1)) := by
      have hreq : r = (r - 1) + 1 := by omega
      conv_lhs => rw [hreq]
      rw [pow_succ]; ring
    rw [hpow]
    rw [hrq] at hq
    push_cast at hq
    linear_combination -((-1 : ℚ)^(r - 1)) * hq
  · by_cases hkeq : k = j
    · subst hkeq; unfold B_rat; simp
    · unfold B_rat; simp [show ¬ (k ≤ j) by omega, show ¬ (k + 1 ≤ j) by omega]

lemma sum_Icc_succ_bot {α : Type*} [AddCommMonoid α] {f : ℕ → α} {a b : ℕ} (h : a ≤ b) :
    ∑ i ∈ Finset.Icc a b, f i = f a + ∑ i ∈ Finset.Icc (a + 1) b, f i := by
  have h1 : Finset.Icc a b = insert a (Finset.Icc (a + 1) b) := by
    ext x; simp only [mem_Icc, mem_insert]; omega
  rw [h1, Finset.sum_insert (by simp)]

-- R1 and R2 for F_rat!
lemma F_rat_R1 {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) :
    F_rat (n + 1) k + (n : ℚ)^2 * F_rat (n - 1) k =
    F_rat n (k + 1) + (2 * (n : ℚ) - 1) * F_rat n k + F_rat n (k - 1) := by
  -- Extend all sums to Finset.Icc 1 (n + 1) (since A_rat m j = 0 for j > m and B_rat j r = 0 for j < r)
  have hF_ext : ∀ m r, 1 ≤ r → m ≤ n + 1 →
      F_rat m r = ∑ j ∈ Finset.Icc 1 (n + 1), A_rat m j * B_rat j r := by
    intro m r hr hm
    unfold F_rat
    by_cases hrm : r ≤ m
    · apply Finset.sum_subset
      · intro j hj; rw [mem_Icc] at hj ⊢; omega
      · intro j hj hnot
        rw [mem_Icc] at hj hnot
        by_cases hlt : j < r
        · simp [B_rat, show ¬ (r ≤ j) by omega]
        · simp [A_rat, show ¬ (j ≤ m) by omega]
    · have hemp : Finset.Icc r m = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hemp, Finset.sum_empty]
      symm
      apply Finset.sum_eq_zero
      intro j _
      by_cases hlt : j < r
      · simp [B_rat, show ¬ (r ≤ j) by omega]
      · simp [A_rat, show ¬ (j ≤ m) by omega]
  rw [hF_ext (n + 1) k (by omega) le_rfl,
      hF_ext (n - 1) k (by omega) (by omega),
      hF_ext n (k + 1) (by omega) (by omega),
      hF_ext n k (by omega) (by omega),
      hF_ext n (k - 1) (by omega) (by omega)]
  have hL :
      (∑ j ∈ Finset.Icc 1 (n + 1), A_rat (n + 1) j * B_rat j k) +
      (n : ℚ)^2 * (∑ j ∈ Finset.Icc 1 (n + 1), A_rat (n - 1) j * B_rat j k) -
      (2 * (n : ℚ) + 1) * (∑ j ∈ Finset.Icc 1 (n + 1), A_rat n j * B_rat j k) =
      ∑ j ∈ Finset.Icc 1 (n + 1), A_rat n (j - 1) * B_rat j k := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rw [mem_Icc] at hj
    have hA := A_rat_R1_id n j hn hj.1 hj.2
    linear_combination B_rat j k * hA
  have hshift :
      ∑ j ∈ Finset.Icc 1 (n + 1), A_rat n (j - 1) * B_rat j k =
      ∑ j ∈ Finset.Icc 1 (n + 1), A_rat n j * B_rat (j + 1) k := by
    -- j = 1 term on LHS is A_rat n 0 * B_rat 1 k = 0 (since k >= 2)!
    -- j = n + 1 term on RHS is A_rat n (n+1) * B_rat (n+2) k = 0!
    rw [sum_Icc_succ_bot (by omega)]
    have h1_0 : A_rat n 0 * B_rat 1 k = 0 := by simp [B_rat, show ¬ (k ≤ 1) by omega]
    rw [h1_0, zero_add]
    conv_rhs => rw [Finset.sum_Icc_succ_top (by omega)]
    have htop_0 : A_rat n (n + 1) * B_rat (n + 1 + 1) k = 0 := by simp [A_rat]
    rw [htop_0, add_zero]
    apply Finset.sum_nbij (fun j => j - 1)
    · intro j hj; rw [mem_Icc] at hj ⊢; omega
    · intro j1 hj1 j2 hj2 heq; rw [mem_coe, mem_Icc] at hj1 hj2; dsimp only at heq; omega
    · intro j hj
      simp only [mem_coe, Set.mem_image, mem_Icc] at hj ⊢
      exact ⟨j + 1, ⟨by omega, by omega⟩, by omega⟩
    · intro j hj; rw [mem_Icc] at hj; rw [show j - 1 + 1 = j by omega]
  have hR :
      ∑ j ∈ Finset.Icc 1 (n + 1), A_rat n j * B_rat (j + 1) k =
      (∑ j ∈ Finset.Icc 1 (n + 1), A_rat n j * B_rat j (k + 1)) -
      2 * (∑ j ∈ Finset.Icc 1 (n + 1), A_rat n j * B_rat j k) +
      (∑ j ∈ Finset.Icc 1 (n + 1), A_rat n j * B_rat j (k - 1)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rw [mem_Icc] at hj
    have hB := B_rat_R1_id j k hj.1 (by omega)
    linear_combination A_rat n j * hB
  linarith

lemma F_rat_R2 {n k : ℕ} (hk : 1 ≤ k) :
    ((n + 1 : ℕ) : ℚ)^2 * (F_rat n k + F_rat n (k + 1)) =
    ((n : ℚ) - (k : ℚ) + 1) * F_rat (n + 1) k + ((n : ℚ) + (k : ℚ) + 1) * F_rat (n + 1) (k + 1) := by
  have hF_ext : ∀ m r, 1 ≤ r → m ≤ n + 1 →
      F_rat m r = ∑ j ∈ Finset.Icc 1 (n + 1), A_rat m j * B_rat j r := by
    intro m r hr hm
    unfold F_rat
    by_cases hrm : r ≤ m
    · apply Finset.sum_subset
      · intro j hj; rw [mem_Icc] at hj ⊢; omega
      · intro j hj hnot
        rw [mem_Icc] at hj hnot
        by_cases hlt : j < r
        · simp [B_rat, show ¬ (r ≤ j) by omega]
        · simp [A_rat, show ¬ (j ≤ m) by omega]
    · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
      symm; apply Finset.sum_eq_zero; intro j _
      by_cases hlt : j < r
      · simp [B_rat, show ¬ (r ≤ j) by omega]
      · simp [A_rat, show ¬ (j ≤ m) by omega]
  rw [hF_ext n k hk (by omega), hF_ext n (k + 1) (by omega) (by omega),
      hF_ext (n + 1) k hk le_rfl, hF_ext (n + 1) (k + 1) (by omega) le_rfl]
  rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  rw [mem_Icc] at hj
  by_cases hjn : j ≤ n
  · have hA := A_rat_step_mul n j hjn
    have hB := B_rat_R2_id j k hj.1 hk
    have hq : ((n + 1 - j : ℕ) : ℚ) = (n : ℚ) + 1 - (j : ℚ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hq] at hA
    linear_combination (B_rat j k + B_rat j (k + 1)) * hA.symm - A_rat (n + 1) j * hB
  · have hjeq : j = n + 1 := by omega
    subst hjeq
    have hA0 : A_rat n (n + 1) = 0 := by simp [A_rat]
    have hB := B_rat_R2_id (n + 1) k (by omega) hk
    rw [hA0]
    push_cast at hB ⊢
    linear_combination -A_rat (n + 1) (n + 1) * hB

-- Polynomial G_poly(m) matching F_rat(k + m, k)
noncomputable def G_poly (m : ℕ) : Polynomial ℚ :=
  ∑ r ∈ Finset.range (m + 1),
    C ((-1 : ℚ)^r / (((m - r).factorial * r.factorial : ℕ) : ℚ)) *
    (∏ i ∈ Finset.range (m - r), (X + C ((r + i + 1 : ℕ) : ℚ)))^2 *
    (∏ s ∈ Finset.range r, (2 * X + C (((2 * r - 1 : ℤ) - (s : ℤ) : ℤ) : ℚ)))

lemma G_poly_eval_eq_F_rat (m k : ℕ) (hk : 1 ≤ k) :
    (G_poly m).eval (k : ℚ) = F_rat (k + m) k := by
  unfold G_poly F_rat
  rw [Polynomial.eval_finsetSum]
  apply Finset.sum_nbij (fun r => k + r)
  · intro r hr; rw [mem_range] at hr; rw [mem_Icc]; omega
  · intro r1 _ r2 _ h; dsimp only at h; omega
  · intro j hj
    simp only [mem_coe, Set.mem_image, mem_Icc, mem_range] at hj ⊢
    exact ⟨j - k, by omega, by omega⟩
  · intro r hr
    rw [mem_range] at hr
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
               Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X,
               Polynomial.eval_ofNat]
    rw [A_rat_fac (by omega)]
    unfold B_rat
    simp only [show k ≤ k + r by omega, show k + r ≠ 0 by omega,
               show k + r - k = r by omega, ↓reduceIte]
    -- Show ∏ i ∈ range (m - r), (k + r + i + 1) = (k + m)! / (k + r)!
    have hprod1 : (∏ i ∈ Finset.range (m - r), ((k : ℚ) + ((r + i + 1 : ℕ) : ℚ))) *
        (((k + r).factorial : ℕ) : ℚ) = (((k + m).factorial : ℕ) : ℚ) := by
      have hnat : (∏ i ∈ Finset.range (m - r), (k + r + i + 1)) * (k + r).factorial = (k + m).factorial := by
        have hstep : ∀ t, (∏ i ∈ Finset.range t, (k + r + i + 1)) * (k + r).factorial = (k + r + t).factorial := by
          intro t
          induction t with
          | zero => simp
          | succ t iht =>
            rw [Finset.prod_range_succ, mul_right_comm, iht, show k + r + (t + 1) = (k + r + t) + 1 by omega,
                Nat.factorial_succ]
            ring
        have := hstep (m - r)
        rwa [show k + r + (m - r) = k + m by omega] at this
      have hq : (∏ i ∈ Finset.range (m - r), ((k + r + i + 1 : ℕ) : ℚ)) * (((k + r).factorial : ℕ) : ℚ) =
          (((k + m).factorial : ℕ) : ℚ) := by
        rw [← Nat.cast_prod, ← Nat.cast_mul, hnat]
      rw [← hq]; congr 1; apply Finset.prod_congr rfl; intro i _; push_cast; ring
    -- Show ∏ s ∈ range r, (2k + 2r - 1 - s) = r! * C(2k + 2r - 1, r)
    have hprod2 : (∏ s ∈ Finset.range r, (2 * (k : ℚ) + ((((2 * r - 1 : ℤ) - (s : ℤ) : ℤ) : ℚ)))) =
        (r.factorial : ℚ) * ((2 * (k + r) - 1).choose r : ℚ) := by
      have hnat : (∏ s ∈ Finset.range r, (2 * (k + r) - 1 - s)) = r.factorial * (2 * (k + r) - 1).choose r := by
        have hdesc := Nat.descFactorial_eq_factorial_mul_choose (2 * (k + r) - 1) r
        rw [← hdesc, Nat.descFactorial_eq_prod_range]
      have hq : (∏ s ∈ Finset.range r, ((2 * (k + r) - 1 - s : ℕ) : ℚ)) =
          (r.factorial : ℚ) * ((2 * (k + r) - 1).choose r : ℚ) := by
        rw [← Nat.cast_prod, ← Nat.cast_mul, hnat]
      rw [← hq]
      apply Finset.prod_congr rfl
      intro s hs
      rw [mem_range] at hs
      have hle : s ≤ 2 * (k + r) - 1 := by omega
      have h1 : 1 ≤ 2 * (k + r) := by omega
      rw [Nat.cast_sub hle, Nat.cast_sub h1]
      push_cast; ring
    have hne1 : ((m - r).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have hne2 : (r.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have hne3 : (((k + r).factorial : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have hsub : k + m - (k + r) = m - r := by omega
    rw [hsub, hprod2]
    have h1' : (∏ i ∈ Finset.range (m - r), ((k : ℚ) + ((r + i + 1 : ℕ) : ℚ))) =
        (((k + m).factorial : ℕ) : ℚ) / (((k + r).factorial : ℕ) : ℚ) :=
      eq_div_of_mul_eq hne3 hprod1
    rw [h1']
    push_cast
    field_simp [hne1, hne2, hne3]

lemma G_poly_eval_neg (m : ℕ) : (G_poly m).eval (-(m : ℚ)) = 1 := by
  unfold G_poly
  rw [Polynomial.eval_finsetSum]
  rw [Finset.sum_eq_single m]
  · simp only [Nat.sub_self, Nat.factorial_zero, one_mul, Finset.range_zero, Finset.prod_empty,
               one_pow, mul_one, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
               Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat]
    have hprod : (∏ s ∈ Finset.range m, (2 * (-(m : ℚ)) + ((((2 * m - 1 : ℤ) - (s : ℤ) : ℤ) : ℚ)))) =
        (-1 : ℚ)^m * (m.factorial : ℚ) := by
      have h1 : ∀ s ∈ Finset.range m,
          2 * (-(m : ℚ)) + ((((2 * m - 1 : ℤ) - (s : ℤ) : ℤ) : ℚ)) = -((s + 1 : ℕ) : ℚ) := by
        intro s _; push_cast; ring
      rw [Finset.prod_congr rfl h1, Finset.prod_neg]
      simp only [Finset.card_range]
      congr 1
      rw [← Nat.cast_prod, Finset.prod_range_add_one_eq_factorial]
    rw [hprod]
    have hne : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m)
    have hsq : (-1 : ℚ)^m * (-1 : ℚ)^m = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    calc (-1 : ℚ)^m / (m.factorial : ℚ) * ((-1 : ℚ)^m * (m.factorial : ℚ))
        = (-1 : ℚ)^m * (-1 : ℚ)^m := by field_simp [hne]
      _ = 1 := hsq
  · intro r hr hne
    rw [mem_range] at hr
    have hlt : r < m := by omega
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_prod,
               Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    have hmem : m - r - 1 ∈ Finset.range (m - r) := Finset.mem_range.2 (by omega)
    have hprod0 : (∏ i ∈ Finset.range (m - r), (-(m : ℚ) + ((r + i + 1 : ℕ) : ℚ))) = 0 := by
      apply Finset.prod_eq_zero hmem
      have : r + (m - r - 1) + 1 = m := by omega
      rw [this]; ring
    rw [hprod0, zero_pow (by norm_num), mul_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_range.2 (Nat.lt_succ_self m)) h

lemma poly_eq_of_nat_ge {p q : Polynomial ℚ} (N : ℕ)
    (h : ∀ k : ℕ, N ≤ k → p.eval (k : ℚ) = q.eval (k : ℚ)) : p = q := by
  have hdiff : p - q = 0 := by
    let d := (p - q).natDegree + 1
    apply poly_eq_zero_of_roots (l := d) (x := fun i : Fin d => ((N + i.val : ℕ) : ℚ))
    · intro i j heq
      have hnat : N + i.val = N + j.val := Nat.cast_injective heq
      exact Fin.ext (by omega)
    · omega
    · intro i
      simp only [Polynomial.eval_sub, h (N + i.val) (by omega), sub_self]
  exact sub_eq_zero.1 hdiff

-- THE KEY POLYNOMIAL INDUCTION: Q_poly m = G_poly m for ALL m : ℕ!
lemma Q_poly_eq_G_poly : ∀ m : ℕ, Q_poly m = G_poly m := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    cases m with
    | zero =>
      apply poly_eq_of_nat_ge 1
      intro k hk
      rw [Q_poly_eval_eq_aShape hk (by omega), G_poly_eval_eq_F_rat 0 k hk]
      rw [aShape_eq_sum_fRow hk]
      simp only [Nat.add_zero, Nat.sub_self]
      rw [Part_zero_eq, Finset.sum_singleton]
      have hfk := fShape_row_one hk
      simp [fRow, isShape_nil, rowLen, fVec, hfk, show k ≠ 0 by omega, F_rat, A_rat, B_rat]
    | succ m' =>
      cases m' with
      | zero =>
        apply poly_eq_of_nat_ge 1
        intro k hk
        rw [Q_poly_eval_eq_aShape hk (by omega), G_poly_eval_eq_F_rat 1 k hk]
        rw [aShape_eq_sum_fRow hk]
        simp only [Nat.add_sub_cancel_left]
        rw [Part_one_eq, Finset.sum_singleton]
        have hfk1 : fShape (k + 1) [k, 1] = k := by
          clear ih
          induction k with
          | zero => omega
          | succ k' ihk =>
            cases k' with
            | zero => exact fShape_two_col
            | succ k'' =>
              unfold fShape
              have hsh : IsShape [k'' + 2, 1] :=
                isShape_cons_iff.2 ⟨by omega, isShape_cons_iff.2 ⟨by omega, isShape_nil, by simp [rowLen]⟩, by simp [rowLen]⟩
              have hsum : ([k'' + 2, 1] : List ℕ).sum = k'' + 2 + 1 := by simp
              simp only [hsh, hsum, and_self, ↓reduceIte, List.length_cons, List.length_nil]
              have hfilt : (Finset.range 2).filter (removable [k'' + 2, 1]) = {0, 1} := by
                ext r; simp only [mem_filter, mem_range, mem_insert, mem_singleton, removable,
                                  List.length_cons, List.length_nil]
                constructor
                · rintro ⟨hr, _⟩; omega
                · rintro (rfl | rfl) <;> simp [rowLen]
              rw [hfilt, Finset.sum_pair (by norm_num)]
              have hrb0 : remBox [k'' + 2, 1] 0 = [k'' + 1, 1] := by simp [remBox, List.getD]
              have hrb1 : remBox [k'' + 2, 1] 1 = [k'' + 2] := by simp [remBox, List.getD]
              rw [hrb0, hrb1, ihk (by omega), fShape_row_one (by omega)]
        have hF1 : F_rat (k + 1) k = (k : ℚ)^2 := by
          unfold F_rat
          rw [Finset.sum_Icc_succ_top (by omega), Finset.Icc_self, Finset.sum_singleton]
          unfold A_rat B_rat
          simp only [show k ≤ k + 1 by omega, le_rfl, show k ≠ 0 by omega, show k + 1 ≠ 0 by omega,
                     Nat.sub_self, show k + 1 - k = 1 by omega, ↓reduceIte, pow_zero, pow_one,
                     Nat.factorial_one, Nat.factorial_zero, Nat.choose_self, Nat.choose_zero_right,
                     Nat.choose_one_right, Nat.choose_succ_self_right]
          have h2k : (2 * (k + 1) - 1 : ℕ) = 2 * k + 1 := by omega
          rw [h2k]; push_cast; ring
        rw [hF1]
        simp [fRow, fVec, hfk1, show k ≠ 0 by omega, isShape_cons_iff, isShape_nil, rowLen, hk,
              show 1 + k = k + 1 by omega]
      | succ m0 =>
        -- m = m0 + 2 >= 2! Use finite difference H(X) - H(X - 1) = 0 and evaluate at -(m0 + 2)!
        set m1 := m0 + 1
        have hIH0 : Q_poly m0 = G_poly m0 := ih m0 (by omega)
        have hIH1 : Q_poly m1 = G_poly m1 := ih m1 (by omega)
        let H : Polynomial ℚ := Q_poly (m1 + 1) - G_poly (m1 + 1)
        -- Step 1: For all k >= m1 + 1, H(k) = H(k - 1)!
        have hdiff_nat : ∀ k : ℕ, m1 + 1 ≤ k → H.eval (k : ℚ) = H.eval ((k : ℚ) - 1) := by
          intro k hk
          have hk2 : 2 ≤ k := by omega
          have hkm1 : ((k - 1 : ℕ) : ℚ) = (k : ℚ) - 1 := Nat.cast_sub (by omega)
          have hkp1 : ((k + 1 : ℕ) : ℚ) = (k : ℚ) + 1 := by push_cast; ring
          have hR1_a := aShape_R1 (n := k + m1) (k := k) (by omega) (by omega)
          have hR1_F := F_rat_R1 (n := k + m1) (k := k) (by omega) hk2
          -- Rewrite every term of hR1_a as Q_poly and every term of hR1_F as G_poly!
          have ha1 : (aShape (k + m1 + 1) k : ℚ) = (Q_poly (m1 + 1)).eval (k : ℚ) := by
            rw [show k + m1 + 1 = k + (m1 + 1) by omega]; exact (Q_poly_eval_eq_aShape (by omega) (by omega)).symm
          have ha2 : (aShape (k + m1 - 1) k : ℚ) = (Q_poly m0).eval (k : ℚ) := by
            rw [show k + m1 - 1 = k + m0 by omega]; exact (Q_poly_eval_eq_aShape (by omega) (by omega)).symm
          have ha3 : (aShape (k + m1) (k + 1) : ℚ) = (Q_poly m0).eval ((k + 1 : ℕ) : ℚ) := by
            rw [show k + m1 = (k + 1) + m0 by omega]; exact (Q_poly_eval_eq_aShape (by omega) (by omega)).symm
          have ha4 : (aShape (k + m1) k : ℚ) = (Q_poly m1).eval (k : ℚ) :=
            (Q_poly_eval_eq_aShape (by omega) (by omega)).symm
          have ha5 : (aShape (k + m1) (k - 1) : ℚ) = (Q_poly (m1 + 1)).eval ((k - 1 : ℕ) : ℚ) := by
            rw [show k + m1 = (k - 1) + (m1 + 1) by omega]; exact (Q_poly_eval_eq_aShape (by omega) (by omega)).symm
          have hF1 : F_rat (k + m1 + 1) k = (G_poly (m1 + 1)).eval (k : ℚ) := by
            rw [show k + m1 + 1 = k + (m1 + 1) by omega]; exact (G_poly_eval_eq_F_rat (m1 + 1) k (by omega)).symm
          have hF2 : F_rat (k + m1 - 1) k = (G_poly m0).eval (k : ℚ) := by
            rw [show k + m1 - 1 = k + m0 by omega]; exact (G_poly_eval_eq_F_rat m0 k (by omega)).symm
          have hF3 : F_rat (k + m1) (k + 1) = (G_poly m0).eval ((k + 1 : ℕ) : ℚ) := by
            rw [show k + m1 = (k + 1) + m0 by omega]; exact (G_poly_eval_eq_F_rat m0 (k + 1) (by omega)).symm
          have hF4 : F_rat (k + m1) k = (G_poly m1).eval (k : ℚ) :=
            (G_poly_eval_eq_F_rat m1 k (by omega)).symm
          have hF5 : F_rat (k + m1) (k - 1) = (G_poly (m1 + 1)).eval ((k - 1 : ℕ) : ℚ) := by
            rw [show k + m1 = (k - 1) + (m1 + 1) by omega]; exact (G_poly_eval_eq_F_rat (m1 + 1) (k - 1) (by omega)).symm
          rw [ha1, ha2, ha3, ha4, ha5, hIH0, hIH1] at hR1_a
          rw [hF1, hF2, hF3, hF4, hF5] at hR1_F
          simp only [H, Polynomial.eval_sub, ← hkm1]
          linarith
        -- Step 2: Therefore H = H.comp (X - 1), so H is constant!
        have hcomp : H = H.comp (X - 1) := by
          apply poly_eq_of_nat_ge (m1 + 1)
          intro k hk
          have hX1 : (X - 1 : Polynomial ℚ).eval (k : ℚ) = (k : ℚ) - 1 := by simp
          rw [Polynomial.eval_comp, hX1]
          exact hdiff_nat k hk
        have hconst : H = C (H.eval (-(m1 + 1 : ℚ))) := by
          apply poly_eq_of_nat_ge 0
          intro k _
          rw [Polynomial.eval_C]
          have hshift : ∀ t : ℕ, H.eval (-(m1 + 1 : ℚ) + (t : ℚ)) = H.eval (-(m1 + 1 : ℚ)) := by
            intro t
            induction t with
            | zero => simp
            | succ t iht =>
              have hstep := congrArg (fun p => p.eval (-(m1 + 1 : ℚ) + ((t + 1 : ℕ) : ℚ))) hcomp
              have hX1 : (X - 1 : Polynomial ℚ).eval (-(m1 + 1 : ℚ) + ((t + 1 : ℕ) : ℚ)) =
                  -(m1 + 1 : ℚ) + (t : ℚ) := by simp; push_cast; ring
              rw [Polynomial.eval_comp, hX1] at hstep
              exact hstep.trans iht
          have := hshift (k + (m1 + 1))
          have harg : -(m1 + 1 : ℚ) + ((k + (m1 + 1) : ℕ) : ℚ) = (k : ℚ) := by push_cast; ring
          rwa [harg] at this
        have hval0 : H.eval (-(m1 + 1 : ℚ)) = 0 := by
          have hneg : (-(m1 + 1 : ℚ)) = -(((m1 + 1 : ℕ) : ℚ)) := by push_cast; ring
          simp only [H, Polynomial.eval_sub, hneg, Q_poly_eval_neg, G_poly_eval_neg, sub_self]
        rw [hval0, map_zero] at hconst
        exact sub_eq_zero.1 hconst

lemma aShape_0_0 : aShape 0 0 = 1 := by
  unfold aShape; rw [Part_zero_eq]
  have hf : ({[]} : Finset (List ℕ)).filter (fun lam => rowLen lam 0 = 0) = {[]} := by
    ext lam; simp only [mem_filter, mem_singleton, and_iff_left_iff_imp]; rintro rfl; rfl
  rw [hf, Finset.sum_singleton]; rfl

lemma aShape_0_1 : aShape 0 1 = 0 := by
  unfold aShape; rw [Part_zero_eq]; simp [rowLen]

lemma aShape_1_0 : aShape 1 0 = 0 := by
  unfold aShape; rw [Part_one_eq]; simp [rowLen]

lemma aShape_1_1 : aShape 1 1 = 1 := by
  unfold aShape; rw [Part_one_eq]
  have hf : ({[1]} : Finset (List ℕ)).filter (fun lam => rowLen lam 0 = 1) = {[1]} := by
    ext lam; simp only [mem_filter, mem_singleton, and_iff_left_iff_imp]; rintro rfl; rfl
  rw [hf, Finset.sum_singleton, fShape_one_one]; norm_num

-- Immediate consequence: aShape(n, k) = F_rat(n, k) for ALL n <= 2 * k + 1!
lemma aShape_eq_F_rat {n k : ℕ} (hsec : n ≤ 2 * k + 1) :
    (aShape n k : ℚ) = F_rat n k := by
  by_cases hk0 : k = 0
  · subst hk0
    have hn : n = 0 ∨ n = 1 := by omega
    rcases hn with rfl | rfl
    · rw [aShape_0_0]; unfold F_rat A_rat B_rat; simp
    · rw [aShape_1_0]; unfold F_rat
      rw [Finset.sum_Icc_succ_top (by omega), Finset.Icc_self, Finset.sum_singleton]
      unfold A_rat B_rat; norm_num
  have hk1 : 1 ≤ k := by omega
  by_cases hkn : k ≤ n
  · set m := n - k with hm_def
    have h1 : k + m = n := by omega
    rw [← h1, ← Q_poly_eval_eq_aShape hk1 (by omega), Q_poly_eq_G_poly m,
        G_poly_eval_eq_F_rat m k hk1]
  · -- k > n: both sides 0!
    have hL : aShape n k = 0 := by
      unfold aShape
      have hfilt : (Part n).filter (fun lam => rowLen lam 0 = k) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro lam hlam heq
        have := (mem_Part.1 hlam).2
        have := rowLen_le_sum (lam := lam) 0
        omega
      rw [hfilt, Finset.sum_empty]
    have hR : F_rat n k = 0 := by
      unfold F_rat; rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    rw [hL, hR, Nat.cast_zero]

-- Therefore aShape satisfies R2 for ALL n, k with n <= 2 * k!
lemma aShape_R2 {n k : ℕ} (hsec : n ≤ 2 * k) :
    ((n + 1 : ℕ) : ℚ)^2 * ((aShape n k : ℚ) + (aShape n (k + 1) : ℚ)) =
    ((n : ℚ) - (k : ℚ) + 1) * (aShape (n + 1) k : ℚ) +
    ((n : ℚ) + (k : ℚ) + 1) * (aShape (n + 1) (k + 1) : ℚ) := by
  by_cases hk0 : k = 0
  · subst hk0
    have hn0 : n = 0 := by omega
    subst hn0
    simp [aShape_0_0, aShape_0_1, aShape_1_0, aShape_1_1]
  have hk1 : 1 ≤ k := by omega
  rw [aShape_eq_F_rat (by omega), aShape_eq_F_rat (by omega),
      aShape_eq_F_rat (by omega), aShape_eq_F_rat (by omega)]
  exact F_rat_R2 hk1

-- ============================================================================
-- Part 5: Summing R1 and R2 to S1 and S2 over ℤ
-- ============================================================================

def aZ (n k : ℕ) : ℤ := (aShape n k : ℤ)

def BZ (n k : ℕ) : ℤ := ∑ j ∈ Finset.Icc k n, aZ n j

lemma aZ_eq_zero_of_gt {n k : ℕ} (h : n < k) : aZ n k = 0 := by
  unfold aZ aShape
  have hfilt : (Part n).filter (fun lam => rowLen lam 0 = k) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro lam hlam heq
    have := (mem_Part.1 hlam).2
    have := rowLen_le_sum (lam := lam) 0
    omega
  rw [hfilt, Finset.sum_empty, Nat.cast_zero]

lemma BZ_step (n k : ℕ) : BZ n k = BZ n (k + 1) + aZ n k := by
  unfold BZ
  by_cases hkn : k ≤ n
  · rw [sum_Icc_succ_bot hkn]; ring
  · rw [Finset.Icc_eq_empty (by omega), Finset.Icc_eq_empty (by omega),
        Finset.sum_empty, aZ_eq_zero_of_gt (by omega), add_zero]

lemma BZ_eq_sum_Icc_ge {n k M : ℕ} (hM : n ≤ M) :
    BZ n k = ∑ j ∈ Finset.Icc k M, aZ n j := by
  unfold BZ
  by_cases hkn : k ≤ n
  · apply Finset.sum_subset
    · intro j hj; rw [mem_Icc] at hj ⊢; omega
    · intro j hj hnot; rw [mem_Icc] at hj hnot; exact aZ_eq_zero_of_gt (by omega)
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    symm; apply Finset.sum_eq_zero
    intro j hj; rw [mem_Icc] at hj; exact aZ_eq_zero_of_gt (by omega)

lemma aZ_R1 {n k : ℕ} (hn : 1 ≤ n) (hsec : n + 1 ≤ 2 * k) :
    aZ (n + 1) k + (n : ℤ)^2 * aZ (n - 1) k =
    aZ n (k + 1) + (2 * (n : ℤ) - 1) * aZ n k + aZ n (k - 1) := by
  have h := aShape_R1 hn hsec
  exact_mod_cast h

lemma aZ_R2 {n k : ℕ} (hsec : n ≤ 2 * k) :
    ((n : ℤ) + 1)^2 * (aZ n k + aZ n (k + 1)) =
    ((n : ℤ) - (k : ℤ) + 1) * aZ (n + 1) k + ((n : ℤ) + (k : ℤ) + 1) * aZ (n + 1) (k + 1) := by
  have h := aShape_R2 hsec
  have h' : ((n : ℚ) + 1)^2 * ((aShape n k : ℚ) + (aShape n (k + 1) : ℚ)) =
      ((n : ℚ) - (k : ℚ) + 1) * (aShape (n + 1) k : ℚ) +
      ((n : ℚ) + (k : ℚ) + 1) * (aShape (n + 1) (k + 1) : ℚ) := by
    push_cast at h ⊢; exact h
  exact_mod_cast h'

lemma BZ_S1 (n k : ℕ) (hn : 1 ≤ n) (hsec : n + 1 ≤ 2 * k) :
    BZ (n + 1) k + (n : ℤ)^2 * BZ (n - 1) k - (2 * (n : ℤ) + 1) * BZ n k - aZ n (k - 1) + aZ n k = 0 := by
  set M := max (n + 1) k
  rw [BZ_eq_sum_Icc_ge (M := M) (by omega),
      BZ_eq_sum_Icc_ge (M := M) (by omega),
      BZ_eq_sum_Icc_ge (M := M) (by omega)]
  have hsum : ∑ j ∈ Finset.Icc k M, (aZ (n + 1) j + (n : ℤ)^2 * aZ (n - 1) j) =
      ∑ j ∈ Finset.Icc k M, (aZ n (j + 1) + (2 * (n : ℤ) - 1) * aZ n j + aZ n (j - 1)) := by
    apply Finset.sum_congr rfl
    intro j hj; rw [mem_Icc] at hj
    exact aZ_R1 hn (by omega)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hshift_p : ∑ j ∈ Finset.Icc k M, aZ n (j + 1) = (∑ j ∈ Finset.Icc k M, aZ n j) - aZ n k := by
    have hkM : k ≤ M := by omega
    conv_rhs => rw [sum_Icc_succ_bot hkM]
    have h1 : ∑ j ∈ Finset.Icc k M, aZ n (j + 1) = ∑ j ∈ Finset.Icc (k + 1) (M + 1), aZ n j := by
      apply Finset.sum_nbij (· + 1)
      · intro j hj; rw [mem_Icc] at hj ⊢; omega
      · intro _ _ _ _ h; dsimp only at h; omega
      · intro j hj; simp only [mem_coe, Set.mem_image, mem_Icc] at hj ⊢; exact ⟨j - 1, ⟨by omega, by omega⟩, by omega⟩
      · intro _ _; rfl
    rw [h1, Finset.sum_Icc_succ_top (by omega), aZ_eq_zero_of_gt (by omega)]
    ring
  have hshift_m : ∑ j ∈ Finset.Icc k M, aZ n (j - 1) = (∑ j ∈ Finset.Icc k M, aZ n j) + aZ n (k - 1) := by
    have hk1 : 1 ≤ k := by omega
    have hkM : k ≤ M := by omega
    have h1 : ∑ j ∈ Finset.Icc k M, aZ n (j - 1) = ∑ j ∈ Finset.Icc (k - 1) (M - 1), aZ n j := by
      apply Finset.sum_nbij (· - 1)
      · intro j hj; rw [mem_Icc] at hj ⊢; omega
      · intro j1 hj1 j2 hj2 h; rw [mem_coe, mem_Icc] at hj1 hj2; dsimp only at h; omega
      · intro j hj; simp only [mem_coe, Set.mem_image, mem_Icc] at hj ⊢; exact ⟨j + 1, ⟨by omega, by omega⟩, by omega⟩
      · intro _ _; rfl
    rw [h1, sum_Icc_succ_bot (by omega), show k - 1 + 1 = k by omega]
    have h2 : ∑ j ∈ Finset.Icc k M, aZ n j = (∑ j ∈ Finset.Icc k (M - 1), aZ n j) + aZ n M := by
      have := Finset.sum_Icc_succ_top (f := aZ n) (a := k) (b := M - 1) (by omega)
      rwa [show M - 1 + 1 = M by omega] at this
    by_cases hMn : n < M
    · rw [h2, aZ_eq_zero_of_gt hMn]; ring
    · omega
  rw [hshift_p, hshift_m] at hsum
  linarith

lemma BZ_S2 (n k : ℕ) (hsec : n ≤ 2 * k) :
    ((n : ℤ) + 1)^2 * (2 * BZ n k - aZ n k) - (2 * (n : ℤ) + 1) * BZ (n + 1) k +
    ((n : ℤ) + (k : ℤ)) * aZ (n + 1) k = 0 := by
  set M := max (n + 1) k
  have hkM : k ≤ M := by omega
  have hsum : ∑ j ∈ Finset.Icc k M, ((n : ℤ) + 1)^2 * (aZ n j + aZ n (j + 1)) =
      ∑ j ∈ Finset.Icc k M, (((n : ℤ) - (j : ℤ) + 1) * aZ (n + 1) j +
        ((n : ℤ) + (j : ℤ) + 1) * aZ (n + 1) (j + 1)) := by
    apply Finset.sum_congr rfl
    intro j hj; rw [mem_Icc] at hj
    exact aZ_R2 (by omega)
  have hL : ∑ j ∈ Finset.Icc k M, ((n : ℤ) + 1)^2 * (aZ n j + aZ n (j + 1)) =
      ((n : ℤ) + 1)^2 * (2 * BZ n k - aZ n k) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    have h1 : ∑ j ∈ Finset.Icc k M, aZ n j = BZ n k := (BZ_eq_sum_Icc_ge (by omega)).symm
    have h2 : ∑ j ∈ Finset.Icc k M, aZ n (j + 1) = BZ n k - aZ n k := by
      have hs : ∑ j ∈ Finset.Icc k M, aZ n (j + 1) = ∑ j ∈ Finset.Icc (k + 1) (M + 1), aZ n j := by
        apply Finset.sum_nbij (· + 1)
        · intro j hj; rw [mem_Icc] at hj ⊢; omega
        · intro _ _ _ _ h; dsimp only at h; omega
        · intro j hj; simp only [mem_coe, Set.mem_image, mem_Icc] at hj ⊢; exact ⟨j - 1, ⟨by omega, by omega⟩, by omega⟩
        · intro _ _; rfl
      rw [hs, ← BZ_eq_sum_Icc_ge (by omega), BZ_step n k]; ring
    rw [h1, h2]; ring
  have hR : ∑ j ∈ Finset.Icc k M, (((n : ℤ) - (j : ℤ) + 1) * aZ (n + 1) j +
        ((n : ℤ) + (j : ℤ) + 1) * aZ (n + 1) (j + 1)) =
      (2 * (n : ℤ) + 1) * BZ (n + 1) k - ((n : ℤ) + (k : ℤ)) * aZ (n + 1) k := by
    rw [Finset.sum_add_distrib]
    have hshift : ∑ j ∈ Finset.Icc k M, ((n : ℤ) + (j : ℤ) + 1) * aZ (n + 1) (j + 1) =
        ∑ j ∈ Finset.Icc (k + 1) M, ((n : ℤ) + (j : ℤ)) * aZ (n + 1) j := by
      have h1 : ∑ j ∈ Finset.Icc k M, ((n : ℤ) + (j : ℤ) + 1) * aZ (n + 1) (j + 1) =
          ∑ j ∈ Finset.Icc (k + 1) (M + 1), ((n : ℤ) + (j : ℤ)) * aZ (n + 1) j := by
        apply Finset.sum_nbij (· + 1)
        · intro j hj; rw [mem_Icc] at hj ⊢; omega
        · intro _ _ _ _ h; dsimp only at h; omega
        · intro j hj; simp only [mem_coe, Set.mem_image, mem_Icc] at hj ⊢; exact ⟨j - 1, ⟨by omega, by omega⟩, by omega⟩
        · intro j _; push_cast; ring
      rw [h1, Finset.sum_Icc_succ_top (by omega), aZ_eq_zero_of_gt (by omega), mul_zero, add_zero]
    rw [hshift, sum_Icc_succ_bot hkM, add_assoc, ← Finset.sum_add_distrib]
    have hcomb : ∑ j ∈ Finset.Icc (k + 1) M,
        (((n : ℤ) - (j : ℤ) + 1) * aZ (n + 1) j + ((n : ℤ) + (j : ℤ)) * aZ (n + 1) j) =
        (2 * (n : ℤ) + 1) * ∑ j ∈ Finset.Icc (k + 1) M, aZ (n + 1) j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _; ring
    rw [hcomb, ← BZ_eq_sum_Icc_ge (by omega), BZ_step (n + 1) k]
    ring
  rw [hL, hR] at hsum
  linarith

-- ============================================================================
-- Part 2: Robinson-Schensted Bijection & First-Row Patience Sorting
-- ============================================================================

def bumpRow (x : ℕ) : List ℕ → List ℕ × Option ℕ
  | [] => ([x], none)
  | a :: as =>
    if x < a then (x :: as, some a)
    else
      let res := bumpRow x as
      (a :: res.1, res.2)

def unbumpRow (y : ℕ) : List ℕ → List ℕ × ℕ
  | [] => ([], y)
  | [a] => ([y], a)
  | a :: b :: rest =>
    if b < y then
      let res := unbumpRow y (b :: rest)
      (a :: res.1, res.2)
    else (y :: b :: rest, a)

lemma bumpRow_none_spec {x : ℕ} {r r' : List ℕ} (hinc : r.Pairwise (· < ·)) (hnot : x ∉ r)
    (heq : bumpRow x r = (r', none)) :
    r' = r ++ [x] ∧ (∀ a ∈ r, a < x) ∧ r'.Pairwise (· < ·) := by
  induction r generalizing r' with
  | nil =>
    simp only [bumpRow, Prod.mk.injEq, and_true] at heq
    subst heq
    exact ⟨rfl, fun _ h => (by cases h), by simp⟩
  | cons a as ih =>
    simp only [bumpRow] at heq
    by_cases hxa : x < a
    · simp [hxa] at heq
    · simp only [hxa, ↓reduceIte] at heq
      have hne : x ≠ a := fun h => hnot (by simp [h])
      have hax : a < x := by omega
      have hinc_as := (List.pairwise_cons.1 hinc).2
      have hnot_as : x ∉ as := fun h => hnot (by simp [h])
      cases hbr : bumpRow x as with
      | mk r1 opt1 =>
        rw [hbr] at heq
        simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩
        obtain ⟨hr', hall, hp'⟩ := ih hinc_as hnot_as hbr
        refine ⟨by simp [hr'], ?_, ?_⟩
        · intro b hb
          rcases List.mem_cons.mp hb with rfl | hb'
          · exact hax
          · exact hall b hb'
        · rw [hr'] at hp' ⊢
          rw [List.pairwise_cons]
          refine ⟨?_, hp'⟩
          intro b hb
          rcases List.mem_append.mp hb with hb' | hb'
          · exact (List.pairwise_cons.1 hinc).1 b hb'
          · simp at hb'; subst hb'; exact hax

lemma bumpRow_some_spec {x y : ℕ} {r r' : List ℕ} (hinc : r.Pairwise (· < ·)) (hnot : x ∉ r)
    (heq : bumpRow x r = (r', some y)) :
    ∃ (idx : ℕ) (hidx : idx < r.length),
      r[idx] = y ∧ r' = r.set idx x ∧ x < y ∧
      r'.Pairwise (· < ·) ∧ (∀ j, j < idx → (hj : j < r.length) → r[j] < x) ∧
      y ∉ r' ∧ r'.toFinset ∪ {y} = insert x r.toFinset := by
  induction r generalizing r' with
  | nil => simp [bumpRow] at heq
  | cons a as ih =>
    simp only [bumpRow] at heq
    by_cases hxa : x < a
    · simp only [hxa, ↓reduceIte, Prod.mk.injEq, Option.some.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      refine ⟨0, by simp, rfl, rfl, hxa, ?_, fun j hj _ => by omega, ?_, ?_⟩
      · rw [List.pairwise_cons]
        refine ⟨fun b hb => lt_trans hxa ((List.pairwise_cons.1 hinc).1 b hb),
                (List.pairwise_cons.1 hinc).2⟩
      · intro hmem
        rcases List.mem_cons.mp hmem with h1 | h2
        · omega
        · have := (List.pairwise_cons.1 hinc).1 a h2; omega
      · ext z; simp [or_comm, or_left_comm]
    · simp only [hxa, ↓reduceIte] at heq
      have hne : x ≠ a := fun h => hnot (by simp [h])
      have hax : a < x := by omega
      have hinc_as := (List.pairwise_cons.1 hinc).2
      have hnot_as : x ∉ as := fun h => hnot (by simp [h])
      have hfst : r' = a :: (bumpRow x as).1 := (Prod.mk.inj heq).1.symm
      have hsnd : (bumpRow x as).2 = some y := (Prod.mk.inj heq).2
      obtain ⟨idx, hidx, hget, hset, hxy, hp', hlt_before, hynot, hfin⟩ :=
        ih hinc_as hnot_as (Prod.ext rfl hsnd)
      refine ⟨idx + 1, by simp; exact hidx, by simpa using hget, by simp [hfst, hset], hxy, ?_, ?_, ?_, ?_⟩
      · rw [hfst, List.pairwise_cons]
        refine ⟨fun b hb => ?_, hp'⟩
        have hb' : b ∈ (bumpRow x as).1.toFinset ∪ {y} := by
          rw [Finset.mem_union, List.mem_toFinset]; exact Or.inl hb
        rw [hfin, Finset.mem_insert, List.mem_toFinset] at hb'
        rcases hb' with rfl | hb''
        · exact hax
        · exact (List.pairwise_cons.1 hinc).1 b hb''
      · intro j hj _
        cases j with
        | zero => exact hax
        | succ j' => exact hlt_before j' (by omega) (by omega)
      · rw [hfst]; intro hmem
        rcases List.mem_cons.mp hmem with rfl | h2
        · omega
        · exact hynot h2
      · rw [hfst]
        ext z
        have hz := Finset.ext_iff.1 hfin z
        simp only [List.toFinset_cons, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
        tauto

lemma unbumpRow_bumpRow {x y : ℕ} {r r' : List ℕ} (hinc : r.Pairwise (· < ·)) (hnot : x ∉ r)
    (heq : bumpRow x r = (r', some y)) : unbumpRow y r' = (r, x) := by
  induction r generalizing r' with
  | nil => simp [bumpRow] at heq
  | cons a as ih =>
    simp only [bumpRow] at heq
    by_cases hxa : x < a
    · simp only [hxa, ↓reduceIte, Prod.mk.injEq, Option.some.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      cases as with
      | nil => simp [unbumpRow]
      | cons b rest =>
        have hab : a < b := (List.pairwise_cons.1 hinc).1 b (by simp)
        simp [unbumpRow, show ¬ (b < a) by omega]
    · simp only [hxa, ↓reduceIte] at heq
      have hne : x ≠ a := fun h => hnot (by simp [h])
      have hinc_as := (List.pairwise_cons.1 hinc).2
      have hnot_as : x ∉ as := fun h => hnot (by simp [h])
      cases hbr : bumpRow x as with
      | mk r1 opt1 =>
        rw [hbr] at heq
        simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩
        have hspec := bumpRow_some_spec hinc_as hnot_as hbr
        obtain ⟨idx, hidx, hget, hset, hxy, _, hlt_before, _, _⟩ := hspec
        have hih := ih hinc_as hnot_as hbr
        cases r1 with
        | nil =>
          have hlen : ([] : List ℕ).length = as.length := by rw [hset]; simp
          simp at hlen; omega
        | cons b rest =>
          have hby : b < y := by
            have h0lt : 0 < as.length := by omega
            by_cases hidx0 : idx = 0
            · subst hidx0
              have : (b :: rest)[0]'(by simp) = x := by simp [hset]
              simp at this; omega
            · have : (b :: rest)[0]'(by simp) = as[0]'h0lt := by
                simp [hset, List.getElem_set_ne (show idx ≠ 0 by omega)]
              simp at this
              have hlt0 := hlt_before 0 (by omega) h0lt
              omega
          simp only [unbumpRow, hby, ↓reduceIte, hih]

lemma unbumpRow_spec {y : ℕ} {r' : List ℕ} (hinc : r'.Pairwise (· < ·)) (hne : r' ≠ [])
    (h0 : r'[0]'(List.length_pos_of_ne_nil hne) < y) (hnot : y ∉ r') :
    let res := unbumpRow y r'
    ∃ (idx : ℕ) (hidx : idx < r'.length),
      r'[idx] = res.2 ∧ res.1 = r'.set idx y ∧ res.2 < y ∧
      res.1.Pairwise (· < ·) ∧ (∀ j, idx < j → (hj : j < r'.length) → y < r'[j]) ∧
      res.2 ∉ res.1 ∧ res.1.toFinset ∪ {res.2} = insert y r'.toFinset := by
  induction r' with
  | nil => exact absurd rfl hne
  | cons a as ih =>
    cases as with
    | nil =>
      simp only [unbumpRow]
      simp only [List.getElem_cons_zero] at h0
      refine ⟨0, by simp, rfl, rfl, h0, by simp, fun j hj hj2 => by simp at hj2; omega,
              by simp; omega, ?_⟩
      ext z; simp [or_comm]
    | cons b rest =>
      simp only [unbumpRow]
      by_cases hby : b < y
      · simp only [hby, ↓reduceIte]
        have hinc_as := (List.pairwise_cons.1 hinc).2
        have hnot_as : y ∉ b :: rest := fun h => hnot (by simp [h])
        have hih := ih hinc_as (List.cons_ne_nil _ _) (by simpa using hby) hnot_as
        obtain ⟨idx, hidx, hget, hset, hxy, hp', hgt_after, hxnot, hfin⟩ := hih
        refine ⟨idx + 1, by simp at hidx ⊢; exact hidx, by simpa using hget,
                by simp [hset], hxy, ?_, ?_, ?_, ?_⟩
        · rw [List.pairwise_cons]
          refine ⟨fun z hz => ?_, hp'⟩
          have hz' : z ∈ (unbumpRow y (b :: rest)).1.toFinset ∪ {(unbumpRow y (b :: rest)).2} := by
            rw [Finset.mem_union, List.mem_toFinset]; exact Or.inl hz
          rw [hfin, Finset.mem_insert, List.mem_toFinset] at hz'
          rcases hz' with rfl | hz''
          · simpa using h0
          · exact (List.pairwise_cons.1 hinc).1 z hz''
        · intro j hj hj2
          cases j with
          | zero => omega
          | succ j' => exact hgt_after j' (by omega) (by simp only [List.length_cons] at hj2 ⊢; omega)
        · intro hmem
          rcases List.mem_cons.mp hmem with h1 | h2
          · have hab : a < b := (List.pairwise_cons.1 hinc).1 b (by simp)
            have hbx : b ≤ (unbumpRow y (b :: rest)).2 := by
              rw [← hget]
              cases idx with
              | zero => exact le_rfl
              | succ idx' =>
                exact le_of_lt ((List.pairwise_cons.1 hinc_as).1 _ (List.getElem_mem (by simp at hidx; omega)))
            omega
          · exact hxnot h2
        · ext z
          have hz := Finset.ext_iff.1 hfin z
          simp only [List.toFinset_cons, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
          tauto
      · simp only [hby, ↓reduceIte]
        have hne_yb : y ≠ b := fun h => hnot (by simp [h])
        have hyb : y < b := by omega
        simp only [List.getElem_cons_zero] at h0
        refine ⟨0, by simp, rfl, rfl, h0, ?_, ?_, ?_, ?_⟩
        · rw [List.pairwise_cons]
          refine ⟨fun z hz => ?_, (List.pairwise_cons.1 hinc).2⟩
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact hyb
          · exact lt_trans hyb ((List.pairwise_cons.1 (List.pairwise_cons.1 hinc).2).1 z hz')
        · intro j hj hj2
          cases j with
          | zero => omega
          | succ j' =>
            cases j' with
            | zero => exact hyb
            | succ j'' =>
              have hlt := (List.pairwise_cons.1 (List.pairwise_cons.1 hinc).2).1 _
                (List.getElem_mem (show j'' < rest.length by simp at hj2; omega))
              exact lt_trans hyb hlt
        · intro hmem
          rcases List.mem_cons.mp hmem with h1 | h2
          · omega
          · have := (List.pairwise_cons.1 hinc).1 a h2; omega
        · ext z; simp [or_comm, or_left_comm]

lemma bumpRow_unbumpRow {y : ℕ} {r' : List ℕ} (hinc : r'.Pairwise (· < ·)) (hne : r' ≠ [])
    (h0 : r'[0]'(List.length_pos_of_ne_nil hne) < y) (hnot : y ∉ r') :
    bumpRow (unbumpRow y r').2 (unbumpRow y r').1 = (r', some y) := by
  induction r' with
  | nil => exact absurd rfl hne
  | cons a as ih =>
    cases as with
    | nil =>
      simp only [List.getElem_cons_zero] at h0
      simp [unbumpRow, bumpRow, h0]
    | cons b rest =>
      simp only [unbumpRow]
      by_cases hby : b < y
      · simp only [hby, ↓reduceIte]
        have hinc_as := (List.pairwise_cons.1 hinc).2
        have hnot_as : y ∉ b :: rest := fun h => hnot (by simp [h])
        have hspec := unbumpRow_spec hinc_as (List.cons_ne_nil _ _) (by simpa using hby) hnot_as
        obtain ⟨idx, hidx, hget, _, _, _, _, _, _⟩ := hspec
        have hax : a < (unbumpRow y (b :: rest)).2 := by
          rw [← hget]
          exact (List.pairwise_cons.1 hinc).1 _ (List.getElem_mem hidx)
        simp only [bumpRow, show ¬ ((unbumpRow y (b :: rest)).2 < a) by omega, ↓reduceIte]
        rw [ih hinc_as (List.cons_ne_nil _ _) (by simpa using hby) hnot_as]
      · simp only [hby, ↓reduceIte]
        simp only [List.getElem_cons_zero] at h0
        simp [bumpRow, h0]

-- Full tableau insertion and deletion
def rsInsert (x : ℕ) : List (List ℕ) → List (List ℕ) × ℕ
  | [] => ([[x]], 0)
  | row :: rows =>
    match bumpRow x row with
    | (row', none) => (row' :: rows, 0)
    | (row', some y) =>
      let res := rsInsert y rows
      (row' :: res.1, res.2 + 1)

def rsDelete : List (List ℕ) → ℕ → List (List ℕ) × ℕ
  | [], _ => ([], 0)
  | row :: rows, 0 =>
    let last := row.getLastD 0
    let init := row.dropLast
    if init.isEmpty then (rows, last) else (init :: rows, last)
  | row :: rows, r + 1 =>
    let res := rsDelete rows r
    let ub := unbumpRow res.2 row
    (ub.1 :: res.1, ub.2)

def IsTab (T : List (List ℕ)) : Prop :=
  IsShape (T.map List.length) ∧
  (∀ row ∈ T, row.Pairwise (· < ·)) ∧
  (∀ i j, (hi : i + 1 < T.length) → (hj : j < T[i + 1].length) →
    (T[i]'(by omega)).getD j 0 < T[i + 1][j]) ∧
  T.flatten.Nodup

lemma isTab_nil : IsTab [] := by
  refine ⟨isShape_nil, fun _ h => (by cases h), fun _ _ hi _ => (by simp at hi), by simp⟩

lemma isTab_tail {row : List ℕ} {rows : List (List ℕ)} (h : IsTab (row :: rows)) : IsTab rows := by
  refine ⟨(isShape_cons_iff.1 h.1).2.1, fun r hr => h.2.1 r (by simp [hr]), ?_, ?_⟩
  · intro i j hi hj
    have := h.2.2.1 (i + 1) j (by simp; exact hi) (by simpa using hj)
    simpa using this
  · have := h.2.2.2; simp only [List.flatten_cons] at this
    exact (List.nodup_append.1 this).2.1

lemma getD_eq_getElem_of_lt {l : List ℕ} {j : ℕ} (hj : j < l.length) : l.getD j 0 = l[j] := by
  simp [List.getD, hj]

lemma rsInsert_cons_headD (y : ℕ) (row2 : List ℕ) (rest : List (List ℕ)) :
    (rsInsert y (row2 :: rest)).1.headD [] = (bumpRow y row2).1 := by
  simp only [rsInsert]
  cases bumpRow y row2 with | mk r2' opt2 => cases opt2 <;> rfl

lemma getElem_zero_eq_headD {l : List (List ℕ)} (h : 0 < l.length) : l[0]'h = l.headD [] := by
  cases l with | nil => simp at h | cons a b => rfl

lemma getLastD_eq_getLast {l : List ℕ} (h : l ≠ []) : l.getLastD 0 = l.getLast h := by
  induction l using List.reverseRecOn with
  | nil => exact absurd rfl h
  | append_singleton xs x _ => simp

lemma rsInsert_head_spec {x : ℕ} {T : List (List ℕ)} (hT : IsTab T) (hnot : x ∉ T.flatten) :
    let res := rsInsert x T
    IsTab res.1 ∧
    res.1.flatten.toFinset = insert x T.flatten.toFinset ∧
    addable (T.map List.length) res.2 ∧
    res.1.map List.length = addBox (T.map List.length) res.2 ∧
    rsDelete res.1 res.2 = (T, x) := by
  -- Clean induction on T!
  induction T generalizing x with
  | nil =>
    refine ⟨⟨isShape_cons_iff.2 ⟨by simp, isShape_nil, by simp [rowLen]⟩,
             by simp [rsInsert], fun _ _ hi _ => (by simp [rsInsert] at hi), by simp [rsInsert]⟩,
            by simp [rsInsert], ⟨le_rfl, Or.inl rfl⟩,
            by simp [rsInsert, addBox, List.getD],
            by simp [rsInsert, rsDelete]⟩
  | cons row rows ih =>
    have hrow_inc : row.Pairwise (· < ·) := hT.2.1 row (by simp)
    have hrow_pos : 0 < row.length := (isShape_cons_iff.1 (by simpa using hT.1)).1
    have hrows_tab : IsTab rows := isTab_tail hT
    have hnot_row : x ∉ row := fun h => hnot (by simp [h])
    have hnot_rows : x ∉ rows.flatten := fun h => hnot (by simp [h])
    have hdisj : ∀ a ∈ row, a ∉ rows.flatten := by
      have hnd := hT.2.2.2; simp only [List.flatten_cons, List.nodup_append] at hnd
      exact fun a ha hmem => hnd.2.2 a ha a hmem rfl
    simp only [rsInsert]
    cases hbr : bumpRow x row with
    | mk row' opt =>
      cases opt with
      | none =>
        obtain ⟨hrow'_eq, hall_lt, hrow'_inc⟩ := bumpRow_none_spec hrow_inc hnot_row hbr
        have hlen' : row'.length = row.length + 1 := by simp [hrow'_eq]
        have hadd0 : addable ((row :: rows).map List.length) 0 := ⟨Nat.zero_le _, Or.inl rfl⟩
        have hmap_eq : (row' :: rows).map List.length = addBox ((row :: rows).map List.length) 0 := by
          simp [addBox, List.getD, hlen']
        have hsh' : IsShape ((row' :: rows).map List.length) := by
          rw [hmap_eq]; exact isShape_addBox hT.1 hadd0
        have hnd' : (row' :: rows).flatten.Nodup := by
          simp only [List.flatten_cons, List.nodup_append, hrow'_eq]
          have hnd := hT.2.2.2; simp only [List.flatten_cons, List.nodup_append] at hnd
          refine ⟨⟨hnd.1, by simp, fun a ha b hb => by simp at hb; subst hb; exact fun h => hnot_row (h ▸ ha)⟩,
                  hnd.2.1, fun a ha b hb => ?_⟩
          rcases List.mem_append.mp ha with ha' | ha'
          · exact hnd.2.2 a ha' b hb
          · simp at ha'; subst ha'; exact fun h => hnot_rows (h ▸ hb)
        have hcol' : ∀ i j, (hi : i + 1 < (row' :: rows).length) →
            (hj : j < (row' :: rows)[i + 1].length) →
            ((row' :: rows)[i]'(by omega)).getD j 0 < (row' :: rows)[i + 1][j] := by
          intro i j hi hj
          cases i with
          | zero =>
            have hj_row : j < row.length := by
              have hle := (isShape_cons_iff.1 hT.1).2.2
              have hlen_rows0 : (rows[0]'(by simp at hi; exact hi)).length ≤ row.length := by
                have h1 : rowLen (rows.map List.length) 0 = (rows[0]'(by simp at hi; exact hi)).length := by
                  rw [rowLen_eq_getElem (by simp at hi ⊢; exact hi)]; simp
                omega
              simp only [List.getElem_cons_succ] at hj
              omega
            have h0 := hT.2.2.1 0 j hi hj
            simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h0 ⊢
            rw [hrow'_eq, getD_eq_getElem_of_lt (by simp; omega), List.getElem_append_left hj_row,
                ← getD_eq_getElem_of_lt hj_row]
            exact h0
          | succ i' =>
            have h0 := hT.2.2.1 (i' + 1) j hi hj
            simpa using h0
        refine ⟨⟨hsh', fun r hr => by rcases List.mem_cons.mp hr with rfl | hr'; exacts [hrow'_inc, hT.2.1 r (by simp [hr'])],
                 hcol', hnd'⟩,
                by ext z; simp [hrow'_eq], hadd0, hmap_eq, ?_⟩
        simp only [rsDelete, hrow'_eq, List.getLastD_concat, List.dropLast_concat]
        have hne : row.isEmpty = false := by
          cases row with | nil => simp at hrow_pos | cons _ _ => rfl
        simp [hne]
      | some y =>
        obtain ⟨idx, hidx, hget_y, hset_row', hxy, hrow'_inc, hlt_before, hynot_row', hfin_row'⟩ :=
          bumpRow_some_spec hrow_inc hnot_row hbr
        have hy_mem_row : y ∈ row := hget_y ▸ List.getElem_mem hidx
        have hy_not_rows : y ∉ rows.flatten := hdisj y hy_mem_row
        have hih := ih hrows_tab hy_not_rows
        obtain ⟨hrows'_tab, hfin_rows', hadd_rows, hmap_rows', hdel_rows'⟩ := hih
        have hlen_row' : row'.length = row.length := by simp [hset_row']
        -- Crucial: if (rsInsert y rows).2 = 0, then row2 = rows[0] got y inserted at some idx2 <= idx,
        -- so row2'.length <= row.length (specifically if bumpRow y row2 = none, then row2.length < idx + 1 <= row.length)!
        have hrow2_len_le : rowLen ((rsInsert y rows).1.map List.length) 0 ≤ row'.length := by
          rw [hlen_row', hmap_rows', rowLen_addBox hrows_tab.1 hadd_rows 0]
          split_ifs with h0
          · -- (rsInsert y rows).2 = 0: either rows = [] (so 0 + 1 <= row.length) or bumpRow y rows[0] = none!
            cases rows with
            | nil => simp [rowLen]; omega
            | cons row2 rest =>
              have hbr2 : (bumpRow y row2).2 = none := by
                simp only [rsInsert] at h0
                cases hb2 : bumpRow y row2 with
                | mk r2' opt2 =>
                  cases opt2 with
                  | none => rfl
                  | some z => simp [hb2] at h0
              have hall2 := (bumpRow_none_spec (hrows_tab.2.1 row2 (by simp))
                (fun h => hy_not_rows (by simp [h])) (Prod.ext rfl hbr2)).2.1
              -- If row2.length > idx, then row[idx] < row2[idx], i.e. y < row2[idx], contradicting hall2!
              have hlt_len : row2.length ≤ idx := by
                by_contra hgt
                have hcol0 := hT.2.2.1 0 idx (by simp) (by simp; omega)
                simp only [List.getElem_cons_zero, List.getElem_cons_succ, getD_eq_getElem_of_lt hidx, hget_y] at hcol0
                have hlt_y := hall2 (row2[idx]'(by omega)) (List.getElem_mem (by omega))
                omega
              rw [← h0]
              simp only [List.map_cons, rowLen, List.getD_cons_zero]
              omega
          · exact (isShape_cons_iff.1 hT.1).2.2
        have hadd_full : addable ((row :: rows).map List.length) ((rsInsert y rows).2 + 1) := by
          refine ⟨by simpa using hadd_rows.1, Or.inr ?_⟩
          cases hrz : (rsInsert y rows).2 with
          | zero =>
            simp only [Nat.add_sub_cancel, List.map_cons, rowLen, List.getD_cons_zero]
            have hle := hrow2_len_le
            rw [hlen_row', hmap_rows', hrz, rowLen_addBox hrows_tab.1 (hrz ▸ hadd_rows) 0, if_pos rfl] at hle
            simpa [rowLen] using (show rowLen (rows.map List.length) 0 < row.length by omega)
          | succ r' =>
            rcases hadd_rows.2 with h0 | hlt
            · omega
            · simpa [rowLen, hrz] using hlt
        have hmap_full : (row' :: (rsInsert y rows).1).map List.length =
            addBox ((row :: rows).map List.length) ((rsInsert y rows).2 + 1) := by
          apply shape_ext (isShape_cons_iff.2 ⟨by omega, hrows'_tab.1, hrow2_len_le⟩)
            (isShape_addBox hT.1 hadd_full)
          intro j
          rw [rowLen_addBox hT.1 hadd_full j]
          cases j with
          | zero => simp [rowLen, hlen_row']
          | succ j' =>
            simp only [List.map_cons, rowLen, List.getD_cons_succ, Nat.succ_inj]
            have h1 := congrArg (fun l => rowLen l j') hmap_rows'
            rw [rowLen_addBox hrows_tab.1 hadd_rows j'] at h1
            exact h1
        have hsh_full : IsShape ((row' :: (rsInsert y rows).1).map List.length) := by
          rw [hmap_full]; exact isShape_addBox hT.1 hadd_full
        have hnd_full : (row' :: (rsInsert y rows).1).flatten.Nodup := by
          simp only [List.flatten_cons, List.nodup_append]
          refine ⟨hrow'_inc.imp (fun h => ne_of_lt h), hrows'_tab.2.2.2, fun a ha b hb heq => ?_⟩
          subst heq
          have ha' : a ∈ row'.toFinset ∪ {y} := Finset.mem_union_left _ (List.mem_toFinset.2 ha)
          rw [hfin_row', Finset.mem_insert, List.mem_toFinset] at ha'
          have hb' : a ∈ (rsInsert y rows).1.flatten.toFinset := List.mem_toFinset.2 hb
          rw [hfin_rows', Finset.mem_insert, List.mem_toFinset] at hb'
          rcases hb' with rfl | hb''
          · exact hynot_row' ha
          · rcases ha' with rfl | ha''
            · exact hnot_rows hb''
            · exact hdisj a ha'' hb''
        -- Column strictness between row' and (rsInsert y rows).1[0]!
        have hcol_full : ∀ i j, (hi : i + 1 < (row' :: (rsInsert y rows).1).length) →
            (hj : j < (row' :: (rsInsert y rows).1)[i + 1].length) →
            ((row' :: (rsInsert y rows).1)[i]'(by omega)).getD j 0 <
            (row' :: (rsInsert y rows).1)[i + 1][j] := by
          intro i j hi hj
          cases i with
          | succ i' =>
            have := hrows'_tab.2.2.1 i' j (by simp at hi; exact hi) (by simpa using hj)
            simpa using this
          | zero =>
            simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hj ⊢
            have hj_row' : j < row'.length := by
              have hle := hrow2_len_le
              rw [rowLen_eq_getElem (by simp at hi ⊢; exact hi)] at hle
              simp only [List.getElem_map] at hle
              omega
            rw [getD_eq_getElem_of_lt hj_row']
            -- Analyze (rsInsert y rows).1[0]!
            cases rows with
            | nil =>
              simp only [rsInsert, List.getElem_cons_zero] at hj ⊢
              have hj0 : j = 0 := by simp at hj; omega
              subst hj0
              simp only [List.getElem_cons_zero, hset_row']
              by_cases hidx0 : idx = 0
              · subst hidx0; simp [hxy]
              · rw [List.getElem_set_ne hidx0]
                exact hlt_before 0 (by omega) hrow_pos |>.trans hxy
            | cons row2 rest =>
              have hrow2_inc := hrows_tab.2.1 row2 (by simp)
              have hynot2 : y ∉ row2 := fun h => hy_not_rows (by simp [h])
              have hhead_ins : ∃ row2', (rsInsert y (row2 :: rest)).1[0]'(by simp at hi; exact hi) = row2' ∧
                  row2' = (bumpRow y row2).1 :=
                ⟨(bumpRow y row2).1, (getElem_zero_eq_headD _).trans (rsInsert_cons_headD y row2 rest), rfl⟩
              obtain ⟨row2', hrow2'_eq, hrow2'_def⟩ := hhead_ins
              have hj2' : j < row2'.length := by rw [← hrow2'_eq]; exact hj
              suffices hgoal : row'[j]'hj_row' < row2'[j]'hj2' by
                simpa only [hrow2'_eq] using hgoal
              cases hbr2 : bumpRow y row2 with
              | mk r2' opt2 =>
                rw [hbr2] at hrow2'_def
                dsimp only at hrow2'_def
                subst hrow2'_def
                cases opt2 with
                | none =>
                  obtain ⟨h2eq, hall2, _⟩ := bumpRow_none_spec hrow2_inc hynot2 hbr2
                  subst h2eq
                  by_cases hj_old : j < row2.length
                  · rw [List.getElem_append_left hj_old]
                    have hle_row : row'[j]'hj_row' ≤ row[j]'(by omega) := by
                      simp only [hset_row']
                      by_cases hje : idx = j
                      · subst hje; simp; omega
                      · rw [List.getElem_set_ne hje]
                    have hcol0 := hT.2.2.1 0 j (by simp) (by simpa using hj_old)
                    simp only [List.getElem_cons_zero, List.getElem_cons_succ, getD_eq_getElem_of_lt (show j < row.length by omega)] at hcol0
                    omega
                  · have hjeq : j = row2.length := by simp at hj2'; omega
                    have hj_le_idx : j ≤ idx := by
                      by_contra hgt
                      have hcol0 := hT.2.2.1 0 idx (by simp) (by simp; omega)
                      simp only [List.getElem_cons_zero, List.getElem_cons_succ, getD_eq_getElem_of_lt hidx, hget_y] at hcol0
                      have := hall2 (row2[idx]'(by omega)) (List.getElem_mem (by omega))
                      omega
                    subst hjeq
                    rw [List.getElem_append_right le_rfl]
                    simp only [Nat.sub_self, List.getElem_cons_zero, hset_row']
                    by_cases hji : idx = row2.length
                    · subst hji; simp [hxy]
                    · rw [List.getElem_set_ne hji]
                      exact (hlt_before row2.length (by omega) (by omega)).trans hxy
                | some z =>
                  obtain ⟨idx2, hidx2, _, hset2, hyz, _, hlt_before2, _, _⟩ :=
                    bumpRow_some_spec hrow2_inc hynot2 hbr2
                  subst hset2
                  have hidx2_le : idx2 ≤ idx := by
                    by_contra hgt
                    have hcol0 := hT.2.2.1 0 idx (by simp) (by simp; omega)
                    simp only [List.getElem_cons_zero, List.getElem_cons_succ, getD_eq_getElem_of_lt hidx, hget_y] at hcol0
                    have := hlt_before2 idx (by omega) (by omega)
                    omega
                  by_cases hje2 : j = idx2
                  · subst hje2
                    simp only [List.getElem_set_self, hset_row']
                    by_cases hje : idx = j
                    · subst hje; simp [hxy]
                    · rw [List.getElem_set_ne hje]
                      exact (hlt_before j (by omega) (by omega)).trans hxy
                  · have hle_row : row'[j]'hj_row' ≤ row[j]'(by omega) := by
                      simp only [hset_row']
                      by_cases hje : idx = j
                      · subst hje; simp; omega
                      · rw [List.getElem_set_ne hje]
                    have hj_old : j < row2.length := by simpa using hj2'
                    have hcol0 := hT.2.2.1 0 j (by simp) (by simpa using hj_old)
                    simp only [List.getElem_cons_zero, List.getElem_cons_succ, getD_eq_getElem_of_lt (show j < row.length by omega)] at hcol0
                    rw [List.getElem_set_ne (Ne.symm hje2)]
                    omega
        refine ⟨⟨hsh_full, fun r hr => by
                  rcases List.mem_cons.mp hr with rfl | hr'
                  · exact hrow'_inc
                  · exact hrows'_tab.2.1 r hr',
                 hcol_full, hnd_full⟩,
                ?_, hadd_full, hmap_full, ?_⟩
        · ext z
          have h1 := Finset.ext_iff.1 hfin_row' z
          have h2 := Finset.ext_iff.1 hfin_rows' z
          simp only [List.flatten_cons, List.toFinset_append, Finset.mem_union, Finset.mem_insert,
                     Finset.mem_singleton] at h1 h2 ⊢
          tauto
        · simp only [rsDelete, hdel_rows']
          have hub := unbumpRow_bumpRow hrow_inc hnot_row hbr
          simp [hub]

lemma rsDelete_spec {T : List (List ℕ)} {r : ℕ} (hT : IsTab T)
    (hrem : removable (T.map List.length) r) :
    let res := rsDelete T r
    IsTab res.1 ∧
    res.2 ∈ T.flatten ∧ res.2 ∉ res.1.flatten ∧
    T.flatten.toFinset = insert res.2 res.1.flatten.toFinset ∧
    res.1.map List.length = remBox (T.map List.length) r ∧
    rsInsert res.2 res.1 = (T, r) := by
  induction T generalizing r with
  | nil => simp [removable] at hrem
  | cons row rows ih =>
    have hrow_inc : row.Pairwise (· < ·) := hT.2.1 row (by simp)
    have hrow_pos : 0 < row.length := (isShape_cons_iff.1 (by simpa using hT.1)).1
    have hrows_tab : IsTab rows := isTab_tail hT
    have hdisj : ∀ a ∈ row, a ∉ rows.flatten := by
      have hnd := hT.2.2.2; simp only [List.flatten_cons, List.nodup_append] at hnd
      exact fun a ha hmem => hnd.2.2 a ha a hmem rfl
    cases r with
    | zero =>
      simp only [rsDelete]
      have hrow_ne : row ≠ [] := List.ne_nil_of_length_pos hrow_pos
      have hsplit : row = row.dropLast ++ [row.getLast hrow_ne] := (List.dropLast_append_getLast hrow_ne).symm
      have hlastD : row.getLastD 0 = row.getLast hrow_ne := getLastD_eq_getLast hrow_ne
      rw [hlastD]
      set x := row.getLast hrow_ne
      set init := row.dropLast
      have hinit_inc : init.Pairwise (· < ·) := by
        rw [hsplit] at hrow_inc
        exact (List.pairwise_append.1 hrow_inc).1
      have hall_lt : ∀ a ∈ init, a < x := by
        rw [hsplit] at hrow_inc
        intro a ha
        exact (List.pairwise_append.1 hrow_inc).2.2 a ha x (by simp)
      have hx_not_init : x ∉ init := fun h => lt_irrefl x (hall_lt x h)
      have hbump_init : bumpRow x init = (row, none) := by
        have hstep : ∀ (l : List ℕ), (∀ a ∈ l, a < x) → bumpRow x l = (l ++ [x], none) := by
          intro l
          induction l with
          | nil => intro _; rfl
          | cons a as ihl =>
            intro hall
            have hax : a < x := hall a (by simp)
            simp [bumpRow, show ¬ (x < a) by omega, ihl (fun b hb => hall b (by simp [hb]))]
        rw [hstep init hall_lt, ← hsplit]
      have hlen_lt : rowLen (rows.map List.length) 0 < row.length := by
        simpa [removable, rowLen] using hrem.2
      by_cases hemp : init.isEmpty
      · simp only [hemp, ↓reduceIte]
        have hinit_nil : init = [] := List.isEmpty_iff.1 hemp
        have hrow1 : row = [x] := by rw [hsplit, hinit_nil]; rfl
        have hrows_nil : rows = [] := by
          cases rows with
          | nil => rfl
          | cons r2 rs =>
            have hr2_pos : 0 < r2.length := (isShape_cons_iff.1 (by simpa using hrows_tab.1)).1
            have hr2_len : rowLen ((r2 :: rs).map List.length) 0 = r2.length := rfl
            have hrow_len : row.length = 1 := by rw [hrow1]; rfl
            omega
        subst hrows_nil
        refine ⟨isTab_nil, by simp [hrow1], by simp, by simp [hrow1],
                by simp [remBox, hrow1, List.getD], by simp [rsInsert, hrow1]⟩
      · have hfls : init.isEmpty = false := Bool.eq_false_iff.2 hemp
        simp only [hfls, Bool.false_eq_true, ↓reduceIte]
        have hinit_ne : init ≠ [] := fun h => hemp (by simp [h])
        have hinit_len : init.length = row.length - 1 := List.length_dropLast
        have hrow_ge2 : 2 ≤ row.length := by
          have : 0 < init.length := List.length_pos_of_ne_nil hinit_ne
          omega
        have hmap_eq : (init :: rows).map List.length = remBox ((row :: rows).map List.length) 0 := by
          simp [remBox, List.getD, show ¬ (row.length ≤ 1) by omega, hinit_len]
        have hsh' : IsShape ((init :: rows).map List.length) := by
          rw [hmap_eq]; exact isShape_remBox hT.1 hrem
        have hnd' : (init :: rows).flatten.Nodup := by
          have hnd := hT.2.2.2; simp only [List.flatten_cons, List.nodup_append] at hnd ⊢
          rw [hsplit, List.nodup_append] at hnd
          refine ⟨hnd.1.1, hnd.2.1, fun a ha b hb => hnd.2.2 a (List.mem_append_left _ ha) b hb⟩
        have hcol' : ∀ i j, (hi : i + 1 < (init :: rows).length) →
            (hj : j < (init :: rows)[i + 1].length) →
            ((init :: rows)[i]'(by omega)).getD j 0 < (init :: rows)[i + 1][j] := by
          intro i j hi hj
          cases i with
          | succ i' => simpa using hT.2.2.1 (i' + 1) j hi hj
          | zero =>
            have hj_init : j < init.length := by
              have h1 : rowLen (rows.map List.length) 0 = (rows[0]'(by simp at hi; exact hi)).length := by
                rw [rowLen_eq_getElem (by simp at hi ⊢; exact hi)]; simp
              simp only [List.getElem_cons_succ] at hj
              omega
            have h0 := hT.2.2.1 0 j hi hj
            simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h0 ⊢
            rw [getD_eq_getElem_of_lt hj_init]
            rw [getD_eq_getElem_of_lt (show j < row.length by omega)] at h0
            have heq : init[j]'hj_init = row[j]'(by omega) := List.getElem_dropLast hj_init
            rw [heq]; exact h0
        have hx_mem_row : x ∈ row := by rw [hsplit]; simp
        have hrow_fin : row.toFinset = insert x init.toFinset := by
          conv_lhs => rw [hsplit]
          ext z; simp [or_comm]
        refine ⟨⟨hsh', fun r hr => by rcases List.mem_cons.mp hr with rfl | hr'; exacts [hinit_inc, hT.2.1 r (by simp [hr'])],
                 hcol', hnd'⟩,
                by simp [hx_mem_row],
                by simp only [List.flatten_cons, List.mem_append, not_or]; exact ⟨hx_not_init, hdisj x hx_mem_row⟩,
                by simp only [List.flatten_cons, List.toFinset_append, hrow_fin, Finset.insert_union],
                hmap_eq,
                by simp only [rsInsert, hbump_init]⟩
    | succ r' =>
      have hrem_rows : removable (rows.map List.length) r' := by
        refine ⟨by have := hrem.1; simp only [List.length_map, List.length_cons] at this ⊢; omega,
                by simpa [removable, rowLen] using hrem.2⟩
      have hih := ih hrows_tab hrem_rows
      obtain ⟨hrows'_tab, hy_in_rows, hy_not_rows', hfin_rows, hmap_rows', hins_rows'⟩ := hih
      set y := (rsDelete rows r').2 with hy_def
      set rows' := (rsDelete rows r').1 with hrows'_def
      have hy_not_row : y ∉ row := fun h => hdisj y h hy_in_rows
      -- Show row[0] < y!
      have hrow0_lt_y : row[0]'hrow_pos < y := by
        -- Trace y in rows: y ∈ rows[i0] for some i0, so row[0] < rows[0][0] <= ... <= rows[i0][0] <= y!
        have hchain : ∀ (T' : List (List ℕ)) (hTab : IsTab T'), ∀ z ∈ T'.flatten,
            ∀ (hne : 0 < T'.length),
              (T'[0]'hne)[0]'(by
                cases T' with
                | nil => simp at hne
                | cons a b => exact (isShape_cons_iff.1 (by simpa using hTab.1)).1) ≤ z := by
          intro T'
          induction T' with
          | nil => intro _ _ hz hne; simp at hne
          | cons a bs ihT =>
            intro hTab z hz _
            simp only [List.flatten_cons, List.mem_append] at hz
            have ha_pos : 0 < a.length := (isShape_cons_iff.1 hTab.1).1
            rcases hz with hza | hzb
            · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hza
              cases j with
              | zero => exact le_rfl
              | succ j' => exact le_of_lt ((List.pairwise_iff_getElem.1 (hTab.2.1 a (by simp))) 0 (j' + 1) ha_pos hj (by omega))
            · have hbs_pos : 0 < bs.length := by
                cases bs with | nil => simp at hzb | cons _ _ => simp
              have hle := ihT (isTab_tail hTab) z hzb hbs_pos
              have hbs0_pos : 0 < (bs[0]'hbs_pos).length :=
                (isTab_tail hTab).1.1 _ (List.mem_map.2 ⟨_, List.getElem_mem hbs_pos, rfl⟩)
              have hcol0 := hTab.2.2.1 0 0 (by simp; exact hbs_pos) (by simp; exact hbs0_pos)
              simp only [List.getElem_cons_zero, List.getElem_cons_succ, getD_eq_getElem_of_lt ha_pos] at hcol0
              exact le_trans (le_of_lt hcol0) hle
        have hrows_pos : 0 < rows.length := by
          have := hrem_rows.1; simp at this; omega
        have hle := hchain rows hrows_tab y hy_in_rows hrows_pos
        have hrows0_pos : 0 < (rows[0]'hrows_pos).length :=
          hrows_tab.1.1 _ (List.mem_map.2 ⟨_, List.getElem_mem hrows_pos, rfl⟩)
        have hcol0 := hT.2.2.1 0 0 (by simp; exact hrows_pos) (by simp; exact hrows0_pos)
        simp only [List.getElem_cons_zero, List.getElem_cons_succ, getD_eq_getElem_of_lt hrow_pos] at hcol0
        exact lt_of_lt_of_le hcol0 hle
      have hub_spec := unbumpRow_spec hrow_inc (List.ne_nil_of_length_pos hrow_pos) hrow0_lt_y hy_not_row
      obtain ⟨idx, hidx, hget_x, hset_row', hxy, hrow'_inc, hgt_after, hx_not_row', hfin_row'⟩ := hub_spec
      set row' := (unbumpRow y row).1 with hrow'_def
      set x := (unbumpRow y row).2 with hx_def
      have hx_in_row : x ∈ row := hget_x ▸ List.getElem_mem hidx
      have hlen_row' : row'.length = row.length := by simp [hset_row']
      have hmap_full : (row' :: rows').map List.length = remBox ((row :: rows).map List.length) (r' + 1) := by
        have hlen_le : rowLen (rows'.map List.length) 0 ≤ row'.length := by
          rw [hlen_row', hmap_rows', rowLen_remBox hrows_tab.1 hrem_rows 0]
          have := (isShape_cons_iff.1 hT.1).2.2
          split_ifs with h0
          · subst h0; omega
          · omega
        apply shape_ext (isShape_cons_iff.2 ⟨by omega, hrows'_tab.1, hlen_le⟩) (isShape_remBox hT.1 hrem)
        intro j
        rw [rowLen_remBox hT.1 hrem j]
        cases j with
        | zero => simp [rowLen, hlen_row']
        | succ j' =>
          simp only [List.map_cons, rowLen, List.getD_cons_succ, Nat.succ_inj]
          have h1 := congrArg (fun l => rowLen l j') hmap_rows'
          rw [rowLen_remBox hrows_tab.1 hrem_rows j'] at h1
          exact h1
      have hsh_full : IsShape ((row' :: rows').map List.length) := by
        rw [hmap_full]; exact isShape_remBox hT.1 hrem
      have hnd_full : (row' :: rows').flatten.Nodup := by
        simp only [List.flatten_cons, List.nodup_append]
        refine ⟨hrow'_inc.imp (fun h => ne_of_lt h), hrows'_tab.2.2.2, fun a ha b hb heq => ?_⟩
        subst heq
        have ha' : a ∈ row'.toFinset ∪ {x} := Finset.mem_union_left _ (List.mem_toFinset.2 ha)
        rw [hfin_row', Finset.mem_insert, List.mem_toFinset] at ha'
        have hb' : a ∈ rows.flatten.toFinset := by
          rw [hfin_rows]; exact Finset.mem_insert_of_mem (List.mem_toFinset.2 hb)
        rw [List.mem_toFinset] at hb'
        rcases ha' with rfl | ha''
        · exact hy_not_rows' hb
        · exact hdisj a ha'' hb'
      -- Column strictness between row' and rows'[0]:
      have hcol_full : ∀ i j, (hi : i + 1 < (row' :: rows').length) →
          (hj : j < (row' :: rows')[i + 1].length) →
          ((row' :: rows')[i]'(by omega)).getD j 0 < (row' :: rows')[i + 1][j] := by
        intro i j hi hj
        cases i with
        | succ i' => simpa using hrows'_tab.2.2.1 i' j (by simp at hi; exact hi) (by simpa using hj)
        | zero =>
          simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hj ⊢
          have hj_row' : j < row'.length := by
            have hle := (isShape_cons_iff.1 hsh_full).2.2
            rw [rowLen_eq_getElem (by simp at hi ⊢; exact hi)] at hle
            simp only [List.getElem_map] at hle
            omega
          rw [getD_eq_getElem_of_lt hj_row']
          revert hi hj
          cases hrows' : rows' with
          | nil => intro hi _; simp at hi
          | cons row2' rest' =>
            intro hi hj
            simp only [List.getElem_cons_zero] at hj ⊢
            have hj2' : j < row2'.length := hj
            have hrows_head : ∃ row2 rest, rows = row2 :: rest ∧ row2 = (bumpRow y row2').1 := by
              rw [hrows'] at hins_rows'
              simp only [rsInsert] at hins_rows'
              cases hb2 : bumpRow y row2' with
              | mk r2 opt2 =>
                cases opt2 with
                | none =>
                  simp only [hb2, Prod.mk.injEq] at hins_rows'
                  exact ⟨r2, rest', hins_rows'.1.symm, rfl⟩
                | some z =>
                  simp only [hb2, Prod.mk.injEq] at hins_rows'
                  exact ⟨r2, (rsInsert z rest').1, hins_rows'.1.symm, rfl⟩
            obtain ⟨row2, rest, hrows_eq, hrow2_eq⟩ := hrows_head
            have hrow2'_inc : row2'.Pairwise (· < ·) := hrows'_tab.2.1 row2' (by simp [hrows'])
            have hynot2' : y ∉ row2' := fun h => hy_not_rows' (by simp [hrows', h])
            have hrow2_le : ∀ (j0 : ℕ) (hj0 : j0 < row2'.length),
                ∃ (hj0' : j0 < row2.length), row2[j0]'hj0' ≤ row2'[j0]'hj0 ∧
                (row2[j0]'hj0' = row2'[j0]'hj0 ∨ row2[j0]'hj0' = y ∧ y < row2'[j0]'hj0) := by
              intro j0 hj0
              cases hb2 : bumpRow y row2' with
              | mk r2 opt2 =>
                have hr2 : row2 = r2 := by rw [hrow2_eq, hb2]
                subst hr2
                cases opt2 with
                | none =>
                  obtain ⟨heq2, _, _⟩ := bumpRow_none_spec hrow2'_inc hynot2' hb2
                  refine ⟨by simp [heq2]; omega, ?_, Or.inl ?_⟩
                  · simp [heq2, List.getElem_append_left hj0]
                  · simp [heq2, List.getElem_append_left hj0]
                | some z =>
                  obtain ⟨idx2, hidx2, hgetz, hset2, hyz, _, _, _, _⟩ := bumpRow_some_spec hrow2'_inc hynot2' hb2
                  refine ⟨by simp [hset2]; exact hj0, ?_, ?_⟩
                  · by_cases hji : idx2 = j0
                    · subst hji; simp [hset2, hgetz]; omega
                    · simp [hset2, List.getElem_set_ne hji]
                  · by_cases hji : idx2 = j0
                    · subst hji; right; simp [hset2, hgetz, hyz]
                    · left; simp [hset2, List.getElem_set_ne hji]
            obtain ⟨hj2, hle2, hcases2⟩ := hrow2_le j hj2'
            have hcol0 := hT.2.2.1 0 j (by simp [hrows_eq]) (by simp [hrows_eq]; exact hj2)
            simp only [List.getElem_cons_zero, List.getElem_cons_succ, hrows_eq,
                       getD_eq_getElem_of_lt (show j < row.length by omega)] at hcol0
            by_cases hje : j = idx
            · subst hje
              simp only [hset_row', List.getElem_set_self]
              rcases hcases2 with heq2 | ⟨_, hylt⟩
              · cases hb2 : bumpRow y row2' with
                | mk r2 opt2 =>
                  have hr2 : row2 = r2 := by rw [hrow2_eq, hb2]
                  subst hr2
                  cases opt2 with
                  | none =>
                    obtain ⟨heq2, hall2, _⟩ := bumpRow_none_spec hrow2'_inc hynot2' hb2
                    have hlt_y : row2'[j]'hj2' < y := hall2 _ (List.getElem_mem hj2')
                    have hcol_last := hT.2.2.1 0 row2'.length (by simp [hrows_eq]) (by simp [hrows_eq, heq2])
                    simp only [List.getElem_cons_zero, List.getElem_cons_succ, hrows_eq] at hcol_last
                    have hr2len_lt : row2'.length < row.length := by
                      have hle_sh := (isShape_cons_iff.1 hT.1).2.2
                      rw [hrows_eq, List.map_cons, rowLen, List.getD_cons_zero, heq2] at hle_sh
                      simp at hle_sh; omega
                    rw [getD_eq_getElem_of_lt hr2len_lt] at hcol_last
                    have hlast_y : row2[row2'.length]'(by simp [heq2]) = y := by simp [heq2]
                    rw [hlast_y] at hcol_last
                    have hgt_y := hgt_after row2'.length hj2' hr2len_lt
                    omega
                  | some z =>
                    obtain ⟨idx2, hidx2, hgetz, hset2, hyz, hr2_inc, _, _, _⟩ :=
                      bumpRow_some_spec hrow2'_inc hynot2' hb2
                    by_cases hcmp : idx2 < j
                    · have hlt := (List.pairwise_iff_getElem.1 hr2_inc) idx2 j (by simp [hset2]; exact hidx2) hj2 hcmp
                      have hy_at : row2[idx2]'(by simp [hset2]; exact hidx2) = y := by simp [hset2]
                      omega
                    · by_cases hcmp2 : idx2 = j
                      · subst hcmp2; simp [hset2, hgetz] at heq2; omega
                      · have hidx2_gt : j < idx2 := by omega
                        have hcol2 := hT.2.2.1 0 idx2 (by simp [hrows_eq]) (by simp [hrows_eq, hset2]; exact hidx2)
                        simp only [List.getElem_cons_zero, List.getElem_cons_succ, hrows_eq] at hcol2
                        have hidx2_lt_row : idx2 < row.length := by
                          have hle_sh := (isShape_cons_iff.1 hT.1).2.2
                          rw [hrows_eq, List.map_cons, rowLen, List.getD_cons_zero, hset2] at hle_sh
                          simp at hle_sh; omega
                        rw [getD_eq_getElem_of_lt hidx2_lt_row] at hcol2
                        have hy_at : row2[idx2]'(by simp [hset2]; exact hidx2) = y := by simp [hset2]
                        rw [hy_at] at hcol2
                        have hgt_y := hgt_after idx2 hidx2_gt hidx2_lt_row
                        omega
              · exact hylt
            · simp only [hset_row', List.getElem_set_ne (Ne.symm hje)]
              omega
      have hres_eq : rsDelete (row :: rows) (r' + 1) = (row' :: rows', x) := by
        simp only [rsDelete, ← hrows'_def, ← hy_def, ← hrow'_def, ← hx_def]
      dsimp only
      rw [hres_eq]
      refine ⟨⟨hsh_full, fun r hr => by
                rcases List.mem_cons.mp hr with rfl | hr'
                · exact hrow'_inc
                · exact hrows'_tab.2.1 r hr',
               hcol_full, hnd_full⟩,
              by simp [hx_in_row],
              by simp only [List.flatten_cons, List.mem_append, not_or]
                 refine ⟨hx_not_row', fun h => ?_⟩
                 have hx_rows : x ∈ rows.flatten.toFinset := by
                   rw [hfin_rows]; exact Finset.mem_insert_of_mem (List.mem_toFinset.2 h)
                 exact hdisj x hx_in_row (List.mem_toFinset.1 hx_rows),
              ?_, hmap_full, ?_⟩
      · ext z
        have h1 := Finset.ext_iff.1 hfin_row' z
        have h2 := Finset.ext_iff.1 hfin_rows z
        simp only [List.flatten_cons, List.toFinset_append, Finset.mem_union, Finset.mem_insert,
                   Finset.mem_singleton] at h1 h2 ⊢
        tauto
      · simp only [rsInsert]
        have hbr := bumpRow_unbumpRow hrow_inc (List.ne_nil_of_length_pos hrow_pos) hrow0_lt_y hy_not_row
        simp [row', x, hbr, hins_rows']

-- Fold rsInsert / rsDelete to build full RSK bijection!
def rsRun : List ℕ → List (List ℕ) × List ℕ
  | [] => ([], [])
  | x :: xs =>
    -- Wait: we want left-to-right insertion! Define via foldl or reverse recursion!
    let rec go (T : List (List ℕ)) (q : List ℕ) : List ℕ → List (List ℕ) × List ℕ
      | [] => (T, q)
      | a :: as =>
        let res := rsInsert a T
        go res.1 (q ++ [res.2]) as
    go [] [] (x :: xs)

lemma rsRun_nil : rsRun [] = ([], []) := rfl

lemma rsRun_concat (l : List ℕ) (x : ℕ) :
    let res := rsRun l
    let ins := rsInsert x res.1
    rsRun (l ++ [x]) = (ins.1, res.2 ++ [ins.2]) := by
  have hgo : ∀ (T : List (List ℕ)) (q : List ℕ) (xs : List ℕ),
      rsRun.go T q (xs ++ [x]) =
      let r := rsRun.go T q xs
      let ins := rsInsert x r.1
      (ins.1, r.2 ++ [ins.2]) := by
    intro T q xs
    induction xs generalizing T q with
    | nil => rfl
    | cons a as ih => simp only [List.cons_append, rsRun.go]; exact ih _ _
  cases l with
  | nil => rfl
  | cons a as => simpa [rsRun] using hgo [] [] (a :: as)

def rsUnrun (P : List (List ℕ)) (q : List ℕ) : List ℕ :=
  q.foldr (fun r (acc : List (List ℕ) × List ℕ) =>
    let d := rsDelete acc.1 r
    (d.1, d.2 :: acc.2)) (P, []) |>.2

lemma rsUnrun_nil (P : List (List ℕ)) : rsUnrun P [] = [] := rfl

lemma rsUnrun_concat (P : List (List ℕ)) (q : List ℕ) (r : ℕ) :
    let d := rsDelete P r
    rsUnrun P (q ++ [r]) = rsUnrun d.1 q ++ [d.2] := by
  have hfold : ∀ (q : List ℕ) (T : List (List ℕ)) (acc : List ℕ),
      (q.foldr (fun r (p : List (List ℕ) × List ℕ) =>
        let d := rsDelete p.1 r; (d.1, d.2 :: p.2)) (T, acc)).2 =
      (q.foldr (fun r (p : List (List ℕ) × List ℕ) =>
        let d := rsDelete p.1 r; (d.1, d.2 :: p.2)) (T, [])).2 ++ acc := by
    intro q
    induction q with
    | nil => intro _ _; simp
    | cons a as ih =>
      intro T acc
      simp only [List.foldr_cons]
      have hfst : ∀ (l : List ℕ) (T : List (List ℕ)) (acc : List ℕ),
          (l.foldr (fun r (p : List (List ℕ) × List ℕ) =>
            let d := rsDelete p.1 r; (d.1, d.2 :: p.2)) (T, acc)).1 =
          (l.foldr (fun r (p : List (List ℕ) × List ℕ) =>
            let d := rsDelete p.1 r; (d.1, d.2 :: p.2)) (T, [])).1 := by
        intro l
        induction l with
        | nil => intro _ _; rfl
        | cons b bs ihb => intro T' acc'; simp only [List.foldr_cons]; rw [ihb T' acc']
      rw [hfst as T acc, ih T acc, List.cons_append]
  unfold rsUnrun
  rw [List.foldr_append]
  simp only [List.foldr_cons, List.foldr_nil]
  exact hfold q (rsDelete P r).1 [(rsDelete P r).2]

-- Chain and TabOf definitions
def IsTabOf (S : Finset ℕ) (lam : List ℕ) (T : List (List ℕ)) : Prop :=
  IsTab T ∧ T.map List.length = lam ∧ T.flatten.toFinset = S

def IsChain : ℕ → List ℕ → List ℕ → Prop
  | 0, lam, q => lam = [] ∧ q = []
  | n + 1, lam, q => IsShape lam ∧ ∃ r q', q = q' ++ [r] ∧ removable lam r ∧ IsChain n (remBox lam r) q'

lemma rsRun_spec (l : List ℕ) (hnd : l.Nodup) :
    let res := rsRun l
    IsTabOf l.toFinset (res.1.map List.length) res.1 ∧
    IsChain l.length (res.1.map List.length) res.2 ∧
    rsUnrun res.1 res.2 = l := by
  induction l using List.reverseRecOn with
  | nil =>
    exact ⟨⟨isTab_nil, rfl, by simp [rsRun_nil]⟩, ⟨rfl, rfl⟩, rfl⟩
  | append_singleton xs x ih =>
    have hnd_xs : xs.Nodup := (List.nodup_append.1 hnd).1
    have hx_not : x ∉ xs := fun h => (List.nodup_append.1 hnd).2.2 x h x (by simp) rfl
    obtain ⟨⟨hT, _, hfin⟩, hch, hun⟩ := ih hnd_xs
    have hx_not_T : x ∉ (rsRun xs).1.flatten := by
      intro h; exact hx_not (List.mem_toFinset.1 (hfin ▸ List.mem_toFinset.2 h))
    have hins := rsInsert_head_spec hT hx_not_T
    obtain ⟨hT', hfin', hadd, hmap', hdel'⟩ := hins
    rw [rsRun_concat xs x]
    dsimp only
    refine ⟨⟨hT', rfl, ?_⟩, ?_, ?_⟩
    · rw [hfin', hfin]; ext z; simp [or_comm]
    · simp only [List.length_append, List.length_singleton]
      refine ⟨hT'.1, (rsInsert x (rsRun xs).1).2, (rsRun xs).2, rfl, ?_, ?_⟩
      · rw [hmap']; exact removable_addBox_self hT.1 hadd
      · rw [hmap', remBox_addBox hT.1 hadd]; exact hch
    · rw [rsUnrun_concat, hdel', hun]

lemma rsUnrun_spec {n : ℕ} {S : Finset ℕ} {lam : List ℕ} {P : List (List ℕ)} {q : List ℕ}
    (hP : IsTabOf S lam P) (hq : IsChain n lam q) :
    let l := rsUnrun P q
    l.length = n ∧ l.Nodup ∧ l.toFinset = S ∧ rsRun l = (P, q) := by
  induction n generalizing S lam P q with
  | zero =>
    rcases hq with ⟨rfl, rfl⟩
    have hPnil : P = [] := by
      cases P with | nil => rfl | cons _ _ => exact absurd hP.2.1 (by simp)
    subst hPnil
    have hS0 : S = ∅ := by have := hP.2.2; simp at this; exact this.symm
    subst hS0
    exact ⟨rfl, by simp [rsUnrun_nil], by simp [rsUnrun_nil], rfl⟩
  | succ n ih =>
    rcases hq with ⟨hsh, r, q', rfl, hrem, hch'⟩
    have hdel := rsDelete_spec hP.1 (by rwa [hP.2.1])
    obtain ⟨hT', hx_in, hx_not', hfin', hmap', hins'⟩ := hdel
    set P' := (rsDelete P r).1 with hP'_def
    set x := (rsDelete P r).2 with hx_def
    have hS' : P'.flatten.toFinset = S.erase x := by
      have h1 : S = insert x P'.flatten.toFinset := by rw [← hP.2.2]; exact hfin'
      rw [h1, Finset.erase_insert (by rwa [List.mem_toFinset])]
    have hP' : IsTabOf (S.erase x) (remBox lam r) P' :=
      ⟨hT', by rw [hmap', hP.2.1], hS'⟩
    have hih := ih hP' hch'
    obtain ⟨hlen', hnd', hfin_l', hrun'⟩ := hih
    rw [rsUnrun_concat P q' r]
    dsimp only
    rw [← hP'_def, ← hx_def]
    have hx_not_l' : x ∉ rsUnrun P' q' := by
      intro h; have := List.mem_toFinset.2 h; rw [hfin_l'] at this; exact (Finset.mem_erase.1 this).1 rfl
    refine ⟨by simp [hlen'], ?_, ?_, ?_⟩
    · rw [List.nodup_append]
      exact ⟨hnd', by simp, fun a ha b hb => by simp at hb; subst hb; exact fun h => hx_not_l' (h ▸ ha)⟩
    · ext z
      simp only [List.toFinset_append, List.toFinset_cons, List.toFinset_nil, Finset.mem_union,
                 Finset.mem_insert, Finset.notMem_empty, or_false, hfin_l', Finset.mem_erase]
      have hxS : x ∈ S := by rw [← hP.2.2, List.mem_toFinset]; exact hx_in
      by_cases hzx : z = x
      · subst hzx; simp [hxS]
      · simp [hzx]
    · rw [rsRun_concat, hrun', hins']

lemma sigma_subtype_ext_sub {α β : Type*} {p : α → Prop} {q : α → β → Prop}
    {a1 a2 : {x // p x}} {b1 : {y // q a1.1 y}} {b2 : {y // q a2.1 y}}
    (ha : a1.1 = a2.1) (hb : b1.1 = b2.1) :
    (⟨a1, b1⟩ : Σ a : {x // p x}, {y // q a.1 y}) = ⟨a2, b2⟩ := by
  cases a1; cases a2; cases b1; cases b2; dsimp at ha hb; subst ha; subst hb; rfl

lemma sigma_subtype_ext_prod {α β γ : Type*} {p : α → Prop} {q : α → β → Prop} {r : α → γ → Prop}
    {a1 a2 : {x // p x}} {b1 : {y // q a1.1 y} × {z // r a1.1 z}}
    {b2 : {y // q a2.1 y} × {z // r a2.1 z}}
    (ha : a1.1 = a2.1) (hb : b1.1.1 = b2.1.1) (hc : b1.2.1 = b2.2.1) :
    (⟨a1, b1⟩ : Σ a : {x // p x}, {y // q a.1 y} × {z // r a.1 z}) = ⟨a2, b2⟩ := by
  rcases a1 with ⟨a1, ha1⟩; rcases a2 with ⟨a2, ha2⟩
  rcases b1 with ⟨⟨b1, hb1⟩, ⟨c1, hc1⟩⟩; rcases b2 with ⟨⟨b2, hb2⟩, ⟨c2, hc2⟩⟩
  dsimp at ha hb hc; subst ha; subst hb; subst hc; rfl

lemma finite_IsChain (n : ℕ) (lam : List ℕ) :
    Finite {q : List ℕ // IsChain n lam q} := by
  have hgen : ∀ (m : ℕ) (mu : List ℕ) (q0 : List ℕ), IsChain m mu q0 →
      q0.length = m ∧ (∀ x ∈ q0, x < m) ∧ mu.sum = m := by
    intro m
    induction m with
    | zero => rintro _ _ ⟨rfl, rfl⟩; simp
    | succ m ihm =>
      rintro mu q0 ⟨hsh0, r0, q1, rfl, hrem0, hch1⟩
      obtain ⟨hl1, hb1, hs1⟩ := ihm _ _ hch1
      have hsum0 : mu.sum = m + 1 := by have := sum_remBox hsh0 hrem0; omega
      have hr0_lt : r0 < m + 1 := by
        have := length_le_sum hsh0; have := hrem0.1; omega
      refine ⟨by simp [hl1], fun x hx => ?_, hsum0⟩
      rcases List.mem_append.mp hx with hx1 | hx2
      · exact Nat.lt_succ_of_lt (hb1 x hx1)
      · simp at hx2; subst hx2; exact hr0_lt
  have hlen_bound : ∀ q', IsChain n lam q' → q'.length = n ∧ ∀ x ∈ q', x < n :=
    fun q' hq' => ⟨(hgen n lam q' hq').1, (hgen n lam q' hq').2.1⟩
  refine Finite.of_injective (fun ⟨q', hq'⟩ => (fun i : Fin n =>
    ⟨q'[i.val]'(by rw [(hlen_bound q' hq').1]; exact i.isLt),
     (hlen_bound q' hq').2 _ (List.getElem_mem _)⟩ : Fin n → Fin n)) ?_
  intro ⟨q1, hq1⟩ ⟨q2, hq2⟩ heq'
  apply Subtype.ext
  apply List.ext_getElem (by rw [(hlen_bound q1 hq1).1, (hlen_bound q2 hq2).1])
  intro i hi1 hi2
  have := congrFun heq' ⟨i, by rwa [← (hlen_bound q1 hq1).1]⟩
  exact congrArg Fin.val this

-- Cardinality of IsChain n lam and IsTabOf S lam both equal fShape n lam!
lemma card_IsChain (n : ℕ) (lam : List ℕ) :
    Nat.card {q : List ℕ // IsChain n lam q} = fShape n lam := by
  induction n generalizing lam with
  | zero =>
    unfold IsChain fShape
    by_cases hnil : lam = []
    · subst hnil
      have heq : {q : List ℕ // ([] : List ℕ) = [] ∧ q = []} ≃ Unit :=
        ⟨fun _ => (), fun _ => ⟨[], rfl, rfl⟩, fun ⟨q, _, hq⟩ => by subst hq; rfl, fun () => rfl⟩
      rw [Nat.card_congr heq]; simp
    · rw [if_neg hnil]
      have hemp : IsEmpty {q : List ℕ // lam = [] ∧ q = []} := ⟨fun ⟨_, h, _⟩ => hnil h⟩
      exact Nat.card_eq_zero.2 (Or.inl hemp)
  | succ n ih =>
    by_cases hc : IsShape lam ∧ lam.sum = n + 1
    · obtain ⟨hsh, hsum⟩ := hc
      unfold fShape
      simp only [hsh, hsum, and_self, ↓reduceIte]
      let R := (Finset.range lam.length).filter (removable lam)
      -- Bijection {q // IsChain (n+1) lam q} ≃ Σ r : R, {q' // IsChain n (remBox lam r) q'}
      have huniq : ∀ {r1 r2 : ℕ} {q1 q2 : List ℕ}, q1 ++ [r1] = q2 ++ [r2] → q1 = q2 ∧ r1 = r2 := by
        intro r1 r2 q1 q2 h
        have hlen : q1.length = q2.length := by
          have := congrArg List.length h; simp at this; omega
        exact ⟨List.append_inj_left h hlen, by simpa using List.append_inj_right h hlen⟩
      have heq : {q : List ℕ // IsChain (n + 1) lam q} ≃
          Σ r : R, {q' : List ℕ // IsChain n (remBox lam r.1) q'} := by
        refine ⟨fun ⟨q, hq⟩ => ?_, fun ⟨⟨r, hr⟩, ⟨q', hq'⟩⟩ => ?_, ?_, ?_⟩
        · have hex : ∃ r q', q = q' ++ [r] ∧ removable lam r ∧ IsChain n (remBox lam r) q' := hq.2
          have hr_spec := Classical.choose_spec hex
          have hq'_spec := Classical.choose_spec hr_spec
          exact ⟨⟨Classical.choose hex, mem_filter.2 ⟨mem_range.2 hq'_spec.2.1.1, hq'_spec.2.1⟩⟩,
                 ⟨Classical.choose hr_spec, hq'_spec.2.2⟩⟩
        · rw [mem_filter] at hr
          exact ⟨q' ++ [r], ⟨hsh, r, q', rfl, hr.2, hq'⟩⟩
        · intro ⟨q, hq⟩
          apply Subtype.ext
          dsimp only
          exact (Classical.choose_spec (Classical.choose_spec hq.2)).1.symm
        · rintro ⟨⟨r, hr⟩, ⟨q', hq'⟩⟩
          have h1 := (Classical.choose_spec (Classical.choose_spec (show IsChain (n + 1) lam (q' ++ [r]) from
            ⟨hsh, r, q', rfl, (mem_filter.1 hr).2, hq'⟩).2)).1
          obtain ⟨hqeq, hreq⟩ := huniq h1
          dsimp only
          apply sigma_subtype_ext_sub (p := (· ∈ R)) (q := fun r q' => IsChain n (remBox lam r) q')
          · exact hreq.symm
          · exact hqeq.symm
      rw [Nat.card_congr heq]
      classical
      have : ∀ r : ℕ, Finite {q' : List ℕ // IsChain n (remBox lam r) q'} :=
        fun r => finite_IsChain n (remBox lam r)
      have : ∀ r : ℕ, Fintype {q' : List ℕ // IsChain n (remBox lam r) q'} :=
        fun r => Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card, Fintype.card_sigma,
          Finset.sum_coe_sort R (fun r => Fintype.card {q' : List ℕ // IsChain n (remBox lam r) q'})]
      apply Finset.sum_congr rfl
      intro r _
      rw [← Nat.card_eq_fintype_card, ih]
    · rw [fShape_eq_zero_of_not_mem hc]
      have hemp : IsEmpty {q : List ℕ // IsChain (n + 1) lam q} := by
        refine ⟨fun ⟨q, hq⟩ => hc ?_⟩
        have hsum_gen : ∀ (m : ℕ) (mu : List ℕ) (q0 : List ℕ), IsChain m mu q0 → mu.sum = m := by
          intro m
          induction m with
          | zero => rintro _ _ ⟨rfl, _⟩; rfl
          | succ m ihm =>
            rintro mu q0 ⟨hsh0, r0, q1, _, hrem0, hch1⟩
            have := ihm _ _ hch1
            have := sum_remBox hsh0 hrem0; omega
        exact ⟨hq.1, hsum_gen (n + 1) lam q hq⟩
      exact Nat.card_eq_zero.2 (Or.inl hemp)

-- Removing the maximum element M from a TabOf S lam gives a unique removable row r!
lemma max_in_tab_corner {S : Finset ℕ} {lam : List ℕ} {T : List (List ℕ)} {M : ℕ}
    (hT : IsTabOf S lam T) (hM : M ∈ S) (hmax : ∀ z ∈ S, z ≤ M) :
    ∃ (r : ℕ) (hr : r < T.length),
      removable lam r ∧
      T[r].getLast (List.ne_nil_of_length_pos (hT.1.1.1 (T[r].length)
        (List.mem_map.2 ⟨T[r], List.getElem_mem hr, rfl⟩))) = M := by
  -- Actually simpler: directly find (r, c) where T[r][c] = M!
  have hM_flat : M ∈ T.flatten := by rw [← List.mem_toFinset, hT.2.2]; exact hM
  rw [List.mem_flatten] at hM_flat
  rcases hM_flat with ⟨row, hrow_mem, hM_row⟩
  obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hrow_mem
  obtain ⟨c, hc, hMc⟩ := List.mem_iff_getElem.mp hM_row
  have hrow_inc : T[r].Pairwise (· < ·) := hT.1.2.1 _ (List.getElem_mem hr)
  -- c MUST be T[r].length - 1 (last element of row r)
  have hc_last : c + 1 = T[r].length := by
    by_contra hne
    have hlt := (List.pairwise_iff_getElem.1 hrow_inc) c (c + 1) hc (by omega) (by omega)
    have hmemS : T[r][c + 1]'(by omega) ∈ S := by
      rw [← hT.2.2, List.mem_toFinset, List.mem_flatten]
      exact ⟨T[r], List.getElem_mem hr, List.getElem_mem (by omega)⟩
    have := hmax _ hmemS; omega
  -- r MUST be removable in lam = T.map List.length!
  have hrem : removable lam r := by
    rw [← hT.2.1]
    refine ⟨by simp; exact hr, ?_⟩
    conv_rhs => rw [rowLen_eq_getElem (by simp; exact hr), List.getElem_map]
    by_cases hr1 : r + 1 < T.length
    · rw [rowLen_eq_getElem (by simp; exact hr1), List.getElem_map]
      by_contra hge
      have hc_lt_next : c < T[r + 1].length := by omega
      have hcol := hT.1.2.2.1 r c hr1 hc_lt_next
      rw [getD_eq_getElem_of_lt hc, hMc] at hcol
      have hmemS : T[r + 1][c]'hc_lt_next ∈ S := by
        rw [← hT.2.2, List.mem_toFinset, List.mem_flatten]
        exact ⟨T[r + 1], List.getElem_mem hr1, List.getElem_mem hc_lt_next⟩
      have := hmax _ hmemS; omega
    · rw [rowLen_eq_zero_of_ge (by simp; omega)]; omega
  refine ⟨r, hr, hrem, ?_⟩
  rw [List.getLast_eq_getElem]
  have hlen_sub : T[r].length - 1 = c := by omega
  simp only [hlen_sub]; exact hMc

def removeCorner (T : List (List ℕ)) (r : ℕ) : List (List ℕ) :=
  if hr : r < T.length then
    if T[r].length ≤ 1 then T.eraseIdx r
    else T.set r T[r].dropLast
  else T

def appendCorner (T : List (List ℕ)) (r M : ℕ) : List (List ℕ) :=
  if hr : r < T.length then T.set r (T[r] ++ [M])
  else if r = T.length then T ++ [[M]]
  else T

lemma map_eraseIdx {α β : Type*} (f : α → β) (l : List α) (i : ℕ) :
    (l.eraseIdx i).map f = (l.map f).eraseIdx i := by
  induction l generalizing i with
  | nil => simp
  | cons a as ih =>
    cases i with
    | zero => simp
    | succ i' => simp [ih]

lemma finite_IsTabOf (S : Finset ℕ) (lam : List ℕ) :
    Finite {T : List (List ℕ) // IsTabOf S lam T} := by
  have hf : Function.Injective (fun x : {T : List (List ℕ) // IsTabOf S lam T} =>
      (fun i : Fin lam.length => fun j : Fin lam[i] =>
        ⟨(x.1[i.val]'(by have hlen : x.1.length = lam.length := (by simpa using congrArg List.length x.2.2.1); have := i.isLt; omega))[j.val]'(by
          have hlen : x.1.length = lam.length := (by simpa using congrArg List.length x.2.2.1)
          have hi' : i.val < x.1.length := by have := i.isLt; omega
          have hget : x.1[i.val].length = lam[i] := by
            have := congrArg (fun l => l.getD i.val 0) x.2.2.1
            simpa [List.getD, hi', i.isLt, Fin.getElem_fin] using this
          rw [hget]; exact j.isLt),
         by have hmem : (x.1[i.val]'(by have hlen : x.1.length = lam.length := (by simpa using congrArg List.length x.2.2.1); have := i.isLt; omega))[j.val]'(by
              have hlen : x.1.length = lam.length := (by simpa using congrArg List.length x.2.2.1)
              have hi' : i.val < x.1.length := by have := i.isLt; omega
              have hget : x.1[i.val].length = lam[i] := by
                have := congrArg (fun l => l.getD i.val 0) x.2.2.1
                simpa [List.getD, hi', i.isLt, Fin.getElem_fin] using this
              rw [hget]; exact j.isLt) ∈ x.1.flatten :=
              List.mem_flatten.2 ⟨_, List.getElem_mem _, List.getElem_mem _⟩
            have hfin : x.1.flatten.toFinset = S := x.2.2.2
            exact (Finset.ext_iff.1 hfin _).1 (List.mem_toFinset.2 hmem)⟩ :
        ∀ i : Fin lam.length, Fin lam[i] → S)) := by
    intro ⟨T1, hT1⟩ ⟨T2, hT2⟩ hfun
    apply Subtype.ext
    have hlen12 : T1.length = T2.length := by
      have h1 := congrArg List.length hT1.2.1
      have h2 := congrArg List.length hT2.2.1
      simp at h1 h2; omega
    apply List.ext_getElem hlen12
    intro i hi1 hi2
    have hilam : i < lam.length := by
      have h1 := congrArg List.length hT1.2.1; simp at h1; omega
    have hrlen1 : T1[i].length = lam[i]'hilam := by
      have := congrArg (fun l => l.getD i 0) hT1.2.1
      simpa [List.getD, hi1, hilam] using this
    have hrlen2 : T2[i].length = lam[i]'hilam := by
      have := congrArg (fun l => l.getD i 0) hT2.2.1
      simpa [List.getD, hi2, hilam] using this
    apply List.ext_getElem (by omega)
    intro j hj1 hj2
    have hjlam : j < lam[i]'hilam := by omega
    have := congrFun (congrFun hfun ⟨i, hilam⟩) ⟨j, hjlam⟩
    exact congrArg Subtype.val this
  exact Finite.of_injective _ hf

lemma card_IsTabOf (n : ℕ) :
    ∀ (S : Finset ℕ) (lam : List ℕ), S.card = n →
      Nat.card {T : List (List ℕ) // IsTabOf S lam T} = fShape n lam := by
  induction n with
  | zero =>
    intro S lam hSc
    have hSe : S = ∅ := Finset.card_eq_zero.1 hSc
    subst hSe
    unfold fShape
    by_cases hnil : lam = []
    · subst hnil
      have heq : {T : List (List ℕ) // IsTabOf ∅ [] T} ≃ Unit := by
        refine ⟨fun _ => (), fun _ => ⟨[], isTab_nil, rfl, rfl⟩, fun ⟨T, hT⟩ => ?_, fun () => rfl⟩
        apply Subtype.ext
        cases T with | nil => rfl | cons _ _ => simp [IsTabOf] at hT
      rw [Nat.card_congr heq]; simp
    · simp only [hnil, ↓reduceIte]
      have hemp : IsEmpty {T : List (List ℕ) // IsTabOf ∅ lam T} := by
        refine ⟨fun ⟨T, hT⟩ => hnil ?_⟩
        cases T with
        | nil => exact hT.2.1.symm
        | cons row _ =>
          have hpos : 0 < row.length := (isShape_cons_iff.1 (by simpa using hT.1.1)).1
          have hmem : row[0]'hpos ∈ (∅ : Finset ℕ) := by
            rw [← hT.2.2, List.mem_toFinset, List.mem_flatten]
            exact ⟨row, by simp, List.getElem_mem hpos⟩
          exact absurd hmem (Finset.notMem_empty _)
      exact Nat.card_eq_zero.2 (Or.inl hemp)
  | succ n ih =>
    intro S lam hSc
    have hSne : S.Nonempty := Finset.card_pos.1 (by omega)
    let M := S.max' hSne
    have hM_mem : M ∈ S := Finset.max'_mem S hSne
    have hM_max : ∀ z ∈ S, z ≤ M := fun z hz => Finset.le_max' S z hz
    let S' := S.erase M
    have hS'_card : S'.card = n := by rw [Finset.card_erase_of_mem hM_mem, hSc]; omega
    by_cases hc : IsShape lam ∧ lam.sum = n + 1
    · obtain ⟨hsh, hsum⟩ := hc
      unfold fShape
      simp only [hsh, hsum, and_self, ↓reduceIte]
      let R := (Finset.range lam.length).filter (removable lam)
      -- Bijection: {T // IsTabOf S lam T} ≃ Σ r : R, {T' // IsTabOf S' (remBox lam r) T'}
      have hrem_tab : ∀ (T : List (List ℕ)) (r : ℕ) (hT : IsTabOf S lam T) (hr : r < T.length),
          removable lam r → T[r].getLast (List.ne_nil_of_length_pos
            (hT.1.1.1 (T[r].length) (List.mem_map.2 ⟨T[r], List.getElem_mem hr, rfl⟩))) = M →
          IsTabOf S' (remBox lam r) (removeCorner T r) ∧ appendCorner (removeCorner T r) r M = T := by
        intro T r hT hr hrem hlast
        have hlen_T : T.length = lam.length := by rw [← hT.2.1, List.length_map]
        have hne_row : T[r] ≠ [] := List.ne_nil_of_length_pos
          (hT.1.1.1 (T[r].length) (List.mem_map.2 ⟨T[r], List.getElem_mem hr, rfl⟩))
        have hsplit : T[r] = T[r].dropLast ++ [M] := by
          rw [← hlast]; exact (List.dropLast_append_getLast hne_row).symm
        have hmap_rc : (removeCorner T r).map List.length = remBox lam r := by
          rw [← hT.2.1]
          have hget : (T.map List.length).getD r 0 = T[r].length := by simp [List.getD, hr]
          unfold removeCorner remBox
          simp only [hr, List.length_map, ↓reduceDIte, ↓reduceIte, hget]
          by_cases hle1 : T[r].length ≤ 1
          · simp only [hle1, ↓reduceIte]; exact map_eraseIdx List.length T r
          · simp only [hle1, ↓reduceIte, List.map_set, List.length_dropLast]
        have hsh_rc : IsShape ((removeCorner T r).map List.length) := by
          rw [hmap_rc]; exact isShape_remBox hsh hrem
        have hM_in_row : M ∈ T[r] := by rw [hsplit]; simp
        have hM_not_drop : M ∉ T[r].dropLast := by
          have hinc := hT.1.2.1 T[r] (List.getElem_mem hr)
          rw [hsplit, List.pairwise_append] at hinc
          intro h; exact lt_irrefl M (hinc.2.2 M h M (by simp))
        have hrow_disj : ∀ i, (hi : i < T.length) → i ≠ r → M ∉ T[i] := by
          intro i hi hne hMi
          -- Use T.flatten.Nodup!
          have hnd := hT.1.2.2.2
          have hcount : ∀ (L : List (List ℕ)) (i1 i2 : ℕ) (h1 : i1 < L.length) (h2 : i2 < L.length),
              L.flatten.Nodup → i1 ≠ i2 → ∀ z ∈ L[i1], z ∉ L[i2] := by
            intro L
            induction L with
            | nil => intro _ _ h1; simp at h1
            | cons a bs ihL =>
              intro i1 i2 h1 h2 hndL hneL z hz1 hz2
              simp only [List.flatten_cons, List.nodup_append] at hndL
              cases i1 with
              | zero =>
                cases i2 with
                | zero => exact hneL rfl
                | succ i2' =>
                  exact hndL.2.2 z hz1 z (List.mem_flatten.2 ⟨bs[i2']'(by simp at h2; omega), List.getElem_mem _, hz2⟩) rfl
              | succ i1' =>
                cases i2 with
                | zero =>
                  exact hndL.2.2 z hz2 z (List.mem_flatten.2 ⟨bs[i1']'(by simp at h1; omega), List.getElem_mem _, hz1⟩) rfl
                | succ i2' =>
                  exact ihL i1' i2' (by simp at h1; omega) (by simp at h2; omega) hndL.2.1 (by omega) z hz1 hz2
          exact hcount T r i hr hi hnd hne.symm M hM_in_row hMi
        -- Case split on T[r].length <= 1 vs >= 2!
        unfold removeCorner
        simp only [hr, ↓reduceDIte]
        by_cases hle1 : T[r].length ≤ 1
        · have hrc_eq : removeCorner T r = T.eraseIdx r := by unfold removeCorner; simp [hr, hle1]
          rw [hrc_eq] at hsh_rc hmap_rc
          simp only [hle1, ↓reduceIte]
          have hTlast : r + 1 = T.length := by
            have hrem' : removable (T.map List.length) r := by rwa [hT.2.1]
            have hnext0 : rowLen (T.map List.length) (r + 1) = 0 := by
              have h1 := hrem'.2
              have h2 : rowLen (T.map List.length) r = T[r].length := by
                rw [rowLen_eq_getElem (by simp; exact hr), List.getElem_map]
              omega
            by_contra hne
            have := (rowLen_pos_iff hT.1.1 (r + 1)).2 (by simp; omega); omega
          have hTr_eq : T[r] = [M] := by
            have hdl : T[r].dropLast = [] := List.eq_nil_of_length_eq_zero (by rw [List.length_dropLast]; omega)
            rw [hsplit, hdl]; rfl
          have hT_split : T = T.eraseIdx r ++ [[M]] := by
            have heq_dl : T.eraseIdx r = T.dropLast := by
              apply List.ext_getElem (by simp [List.length_eraseIdx, hr])
              intro j hj1 hj2
              have hj_lt : j < r := by simp [List.length_eraseIdx, hr] at hj1; omega
              rw [List.getElem_eraseIdx_of_lt (h := hj1) hj_lt, List.getElem_dropLast]
            rw [heq_dl, ← hTr_eq]
            have hneT : T ≠ [] := List.ne_nil_of_length_pos (by omega)
            have hlT : T.getLast hneT = T[r] := by
              rw [List.getLast_eq_getElem]; congr; omega
            rw [← hlT]; exact (List.dropLast_append_getLast hneT).symm
          have hnd' : (T.eraseIdx r).flatten.Nodup := by
            have hnd := hT.1.2.2.2
            rw [hT_split, List.flatten_append, List.nodup_append] at hnd
            exact hnd.1
          have hfin' : (T.eraseIdx r).flatten.toFinset = S' := by
            have h1 : S = insert M (T.eraseIdx r).flatten.toFinset := by
              rw [← hT.2.2]; conv_lhs => rw [hT_split]
              ext z; simp
            have hM_not_er : M ∉ (T.eraseIdx r).flatten := by
              intro hmem
              rw [List.mem_flatten] at hmem
              rcases hmem with ⟨row', hrm, hMr⟩
              obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hrm
              have hj_lt : j < r := by simp [List.length_eraseIdx, hr] at hj; omega
              rw [List.getElem_eraseIdx_of_lt (h := hj) hj_lt] at hMr
              exact hrow_disj j (by omega) (by omega) hMr
            dsimp only [S']
            rw [h1, Finset.erase_insert (by rwa [List.mem_toFinset])]
          have hcol' : ∀ i j, (hi : i + 1 < (T.eraseIdx r).length) →
              (hj : j < (T.eraseIdx r)[i + 1].length) →
              ((T.eraseIdx r)[i]'(by omega)).getD j 0 < (T.eraseIdx r)[i + 1][j] := by
            intro i j hi hj
            have hi1 : i + 1 < r := by simp [List.length_eraseIdx, hr] at hi; omega
            have hi0 : i < (T.eraseIdx r).length := by omega
            have h0 := hT.1.2.2.1 i j (by omega) (by simpa [List.getElem_eraseIdx_of_lt (h := hi) hi1] using hj)
            simpa [List.getElem_eraseIdx_of_lt (h := hi0) (show i < r by omega),
                   List.getElem_eraseIdx_of_lt (h := hi) hi1] using h0
          refine ⟨⟨⟨hsh_rc,
                    fun row' hrm => hT.1.2.1 row' (List.mem_of_mem_eraseIdx hrm), hcol', hnd'⟩,
                   hmap_rc, hfin'⟩, ?_⟩
          unfold appendCorner
          have hlen_er : (T.eraseIdx r).length = r := by simp [List.length_eraseIdx, hr]; omega
          simp only [hlen_er, lt_irrefl, ↓reduceDIte, ↓reduceIte]
          exact hT_split.symm
        · have hrc_eq : removeCorner T r = T.set r T[r].dropLast := by unfold removeCorner; simp [hr, hle1]
          rw [hrc_eq] at hsh_rc hmap_rc
          simp only [hle1, ↓reduceIte]
          have hnd' : (T.set r T[r].dropLast).flatten.Nodup := by
            have hsub : (T.set r T[r].dropLast).flatten.Sublist T.flatten := by
              have hgen : ∀ (L : List (List ℕ)) (i : ℕ) (hi : i < L.length) (l' : List ℕ),
                  l'.Sublist L[i] → (L.set i l').flatten.Sublist L.flatten := by
                intro L
                induction L with
                | nil => intro _ hi; simp at hi
                | cons a bs ihL =>
                  intro i hi l' hsub
                  cases i with
                  | zero => exact List.Sublist.append hsub (List.Sublist.refl _)
                  | succ i' => exact List.Sublist.append (List.Sublist.refl _) (ihL i' (by simp at hi; omega) l' hsub)
              have hsub0 : T[r].dropLast.Sublist T[r] := by
                conv_rhs => rw [hsplit]
                exact List.sublist_append_left _ _
              exact hgen T r hr T[r].dropLast hsub0
            exact hsub.nodup hT.1.2.2.2
          have hfin' : (T.set r T[r].dropLast).flatten.toFinset = S' := by
            have h1 : S = insert M (T.set r T[r].dropLast).flatten.toFinset := by
              rw [← hT.2.2]
              ext z
              simp only [List.mem_toFinset, List.mem_flatten, Finset.mem_insert]
              constructor
              · rintro ⟨row', hrm, hzr⟩
                obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hrm
                by_cases hir : i = r
                · subst hir
                  rw [hsplit, List.mem_append, List.mem_singleton] at hzr
                  rcases hzr with hzd | rfl
                  · right
                    refine ⟨T[i].dropLast, ?_, hzd⟩
                    have hhi : i < (T.set i T[i].dropLast).length := by simp; exact hi
                    have hm : (T.set i T[i].dropLast)[i]'hhi ∈ T.set i T[i].dropLast := List.getElem_mem hhi
                    rwa [List.getElem_set_self] at hm
                  · exact Or.inl rfl
                · right
                  refine ⟨T[i], ?_, hzr⟩
                  have hhi : i < (T.set r T[r].dropLast).length := by simp; exact hi
                  rw [← List.getElem_set_ne (l := T) (i := r) (j := i) (a := T[r].dropLast) (Ne.symm hir) hhi]
                  exact List.getElem_mem hhi
              · rintro (rfl | ⟨row', hrm, hzr⟩)
                · exact ⟨T[r], List.getElem_mem hr, hM_in_row⟩
                · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hrm
                  have hi' : i < T.length := by simp at hi; exact hi
                  by_cases hir : i = r
                  · subst hir
                    simp only [List.getElem_set_self] at hzr
                    exact ⟨T[i], List.getElem_mem hr, by rw [hsplit]; exact List.mem_append_left _ hzr⟩
                  · rw [List.getElem_set_ne (Ne.symm hir)] at hzr
                    exact ⟨T[i], List.getElem_mem hi', hzr⟩
            have hM_not_set : M ∉ (T.set r T[r].dropLast).flatten := by
              intro hmem
              rw [List.mem_flatten] at hmem
              rcases hmem with ⟨row', hrm, hMr⟩
              obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hrm
              have hi' : i < T.length := by simp at hi; exact hi
              by_cases hir : i = r
              · subst hir; simp only [List.getElem_set_self] at hMr; exact hM_not_drop hMr
              · rw [List.getElem_set_ne (Ne.symm hir)] at hMr
                exact hrow_disj i hi' hir hMr
            dsimp only [S']
            rw [h1, Finset.erase_insert (by rwa [List.mem_toFinset])]
          have hcol' : ∀ i j, (hi : i + 1 < (T.set r T[r].dropLast).length) →
              (hj : j < (T.set r T[r].dropLast)[i + 1].length) →
              ((T.set r T[r].dropLast)[i]'(by omega)).getD j 0 < (T.set r T[r].dropLast)[i + 1][j] := by
            intro i j hi hj
            have hi' : i + 1 < T.length := by simpa using hi
            have hj_le_i : j < (T.set r T[r].dropLast)[i].length := by
              have hmono := isShape_step hsh_rc i
              rw [rowLen_eq_getElem (by simp; exact hi'), rowLen_eq_getElem (by simp; omega),
                  List.getElem_map, List.getElem_map] at hmono
              omega
            have hget_same : ∀ k (hk : k < T.length) (m : ℕ) (hm : m < ((T.set r T[r].dropLast)[k]'(by simp; exact hk)).length),
                ∃ (hm' : m < T[k].length), ((T.set r T[r].dropLast)[k]'(by simp; exact hk)).getD m 0 = T[k][m]'hm' := by
              intro k hk m hm
              by_cases hkr : k = r
              · subst hkr
                simp only [List.getElem_set_self] at hm ⊢
                have hmlt : m < T[k].length := by
                  have hdl : T[k].dropLast.length = T[k].length - 1 := List.length_dropLast
                  omega
                refine ⟨hmlt, ?_⟩
                rw [getD_eq_getElem_of_lt hm]
                exact List.getElem_dropLast hm
              · simp only [List.getElem_set_ne (Ne.symm hkr)] at hm ⊢
                exact ⟨hm, getD_eq_getElem_of_lt hm⟩
            obtain ⟨hj1, heq1⟩ := hget_same i (by omega) j hj_le_i
            obtain ⟨hj2, heq2⟩ := hget_same (i + 1) hi' j hj
            rw [heq1, ← getD_eq_getElem_of_lt hj, heq2]
            have h0 := hT.1.2.2.1 i j hi' hj2
            rwa [getD_eq_getElem_of_lt hj1] at h0
          refine ⟨⟨⟨hsh_rc,
                    fun row' hrm => ?_, hcol', hnd'⟩,
                   hmap_rc, hfin'⟩, ?_⟩
          · rcases mem_of_mem_set hrm with hrm' | rfl
            · exact hT.1.2.1 row' hrm'
            · have hinc := hT.1.2.1 T[r] (List.getElem_mem hr)
              rw [hsplit] at hinc; exact (List.pairwise_append.1 hinc).1
          · unfold appendCorner
            simp only [List.length_set, hr, ↓reduceDIte, List.getElem_set_self, List.set_set]
            rw [← hsplit]; exact List.set_getElem_self hr
      -- Reverse map: appendCorner preserves IsTabOf S lam and inverts removeCorner!
      have happ_tab : ∀ (r : ℕ) (T' : List (List ℕ)), removable lam r → IsTabOf S' (remBox lam r) T' →
          IsTabOf S lam (appendCorner T' r M) ∧ removeCorner (appendCorner T' r M) r = T' := by
        intro r T' hrem hT'
        have hadd := addable_remBox_self hsh hrem
        have hlen_T' : T'.length = (remBox lam r).length := by rw [← hT'.2.1, List.length_map]
        have hM_not_T' : M ∉ T'.flatten := by
          rw [← List.mem_toFinset, hT'.2.2]; exact Finset.notMem_erase M S
        have hall_lt_M : ∀ z ∈ T'.flatten, z < M := by
          intro z hz
          have hzS' : z ∈ S' := by rw [← hT'.2.2, List.mem_toFinset]; exact hz
          have hne : z ≠ M := (Finset.mem_erase.1 hzS').1
          have hle := hM_max z (Finset.mem_erase.1 hzS').2
          omega
        have hmap_ac : (appendCorner T' r M).map List.length = lam := by
          rw [← addBox_remBox hsh hrem, ← hT'.2.1]
          unfold appendCorner addBox
          simp only [List.length_map]
          split_ifs with hlt heq
          · have hget : (T'.map List.length).getD r 0 = T'[r].length := by simp [List.getD, hlt]
            rw [List.map_set, List.length_append, List.length_singleton, hget]
          · simp
          · exfalso; have := hadd.1; omega
        have hsh_ac : IsShape ((appendCorner T' r M).map List.length) := by rw [hmap_ac]; exact hsh
        by_cases hlt : r < T'.length
        · have hac_eq : appendCorner T' r M = T'.set r (T'[r] ++ [M]) := by unfold appendCorner; simp [hlt]
          rw [hac_eq] at hsh_ac hmap_ac ⊢
          have hnd : (T'.set r (T'[r] ++ [M])).flatten.Nodup := by
            have hgen : ∀ (L : List (List ℕ)) (i : ℕ) (hi : i < L.length),
                L.flatten.Nodup → M ∉ L.flatten → (L.set i (L[i] ++ [M])).flatten.Nodup := by
              intro L
              induction L with
              | nil => intro _ hi; simp at hi
              | cons a bs ihL =>
                intro i hi hndL hMnot
                simp only [List.flatten_cons, List.nodup_append, List.mem_append, not_or] at hndL hMnot
                cases i with
                | zero =>
                  simp only [List.set_cons_zero, List.getElem_cons_zero, List.flatten_cons, List.nodup_append]
                  refine ⟨⟨hndL.1, by simp, fun x hx y hy => by simp at hy; subst hy; exact fun h => hMnot.1 (h ▸ hx)⟩,
                          hndL.2.1, fun x hx y hy => ?_⟩
                  rcases List.mem_append.mp hx with hx' | hx'
                  · exact hndL.2.2 x hx' y hy
                  · simp at hx'; subst hx'; exact fun h => hMnot.2 (h ▸ hy)
                | succ i' =>
                  simp only [List.set_cons_succ, List.getElem_cons_succ, List.flatten_cons, List.nodup_append]
                  refine ⟨hndL.1, ihL i' (by simp at hi; omega) hndL.2.1 hMnot.2, fun x hx y hy => ?_⟩
                  intro hxy; subst hxy
                  have hy_in : x ∈ (bs.set i' (bs[i']'(by simp at hi; omega) ++ [M])).flatten := hy
                  rw [List.mem_flatten] at hy_in
                  rcases hy_in with ⟨row', hrm, hxr⟩
                  rcases mem_of_mem_set hrm with hrm' | rfl
                  · exact hndL.2.2 x hx x (List.mem_flatten.2 ⟨row', hrm', hxr⟩) rfl
                  · rcases List.mem_append.mp hxr with hx' | hx'
                    · exact hndL.2.2 x hx x (List.mem_flatten.2 ⟨bs[i']'(by simp at hi; omega), List.getElem_mem _, hx'⟩) rfl
                    · simp at hx'; subst hx'; exact hMnot.1 hx
            exact hgen T' r hlt hT'.1.2.2.2 hM_not_T'
          have hfin : (T'.set r (T'[r] ++ [M])).flatten.toFinset = S := by
            ext z
            simp only [List.mem_toFinset, List.mem_flatten]
            constructor
            · rintro ⟨row', hrm, hzr⟩
              rcases mem_of_mem_set hrm with hrm' | rfl
              · have : z ∈ S' := by rw [← hT'.2.2, List.mem_toFinset, List.mem_flatten]; exact ⟨row', hrm', hzr⟩
                exact (Finset.mem_erase.1 this).2
              · rcases List.mem_append.mp hzr with hz1 | hz2
                · have : z ∈ S' := by rw [← hT'.2.2, List.mem_toFinset, List.mem_flatten]; exact ⟨T'[r], List.getElem_mem hlt, hz1⟩
                  exact (Finset.mem_erase.1 this).2
                · simp at hz2; subst hz2; exact hM_mem
            · intro hzS
              by_cases hzM : z = M
              · subst hzM
                refine ⟨T'[r] ++ [M], ?_, by simp⟩
                have hhr : r < (T'.set r (T'[r] ++ [M])).length := by simp; exact hlt
                have hm : (T'.set r (T'[r] ++ [M]))[r]'hhr ∈ T'.set r (T'[r] ++ [M]) := List.getElem_mem hhr
                rwa [List.getElem_set_self] at hm
              · have hzS' : z ∈ S' := Finset.mem_erase.2 ⟨hzM, hzS⟩
                rw [← hT'.2.2, List.mem_toFinset, List.mem_flatten] at hzS'
                rcases hzS' with ⟨row', hrm, hzr⟩
                obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hrm
                by_cases hir : i = r
                · subst hir
                  refine ⟨T'[i] ++ [M], ?_, List.mem_append_left _ hzr⟩
                  have hhi : i < (T'.set i (T'[i] ++ [M])).length := by simp; exact hi
                  have hm : (T'.set i (T'[i] ++ [M]))[i]'hhi ∈ T'.set i (T'[i] ++ [M]) := List.getElem_mem hhi
                  rwa [List.getElem_set_self] at hm
                · refine ⟨T'[i], ?_, hzr⟩
                  have hhi : i < (T'.set r (T'[r] ++ [M])).length := by simp; exact hi
                  rw [← List.getElem_set_ne (l := T') (i := r) (j := i) (a := T'[r] ++ [M]) (Ne.symm hir) hhi]
                  exact List.getElem_mem hhi
          have hcol : ∀ i j, (hi : i + 1 < (T'.set r (T'[r] ++ [M])).length) →
              (hj : j < (T'.set r (T'[r] ++ [M]))[i + 1].length) →
              ((T'.set r (T'[r] ++ [M]))[i]'(by omega)).getD j 0 <
              (T'.set r (T'[r] ++ [M]))[i + 1][j] := by
            intro i j hi hj
            have hi' : i + 1 < T'.length := by simpa using hi
            by_cases hi1r : i + 1 = r
            · subst hi1r
              simp only [List.getElem_set_self, List.getElem_set_ne (show i + 1 ≠ i by omega)] at hj ⊢
              by_cases hj_old : j < T'[i + 1].length
              · rw [List.getElem_append_left hj_old]
                exact hT'.1.2.2.1 i j hi' hj_old
              · have hjeq : j = T'[i + 1].length := by simp at hj; omega
                subst hjeq
                rw [List.getElem_append_right le_rfl]
                simp only [Nat.sub_self, List.getElem_cons_zero]
                have hj_lt_i : T'[i + 1].length < T'[i].length := by
                  have hlt_a := hadd.2
                  rcases hlt_a with h0 | hlt'
                  · omega
                  · rw [← hT'.2.1] at hlt'
                    rw [rowLen_eq_getElem (by simp; exact hi'), rowLen_eq_getElem (by simp; omega),
                        List.getElem_map, List.getElem_map] at hlt'
                    simpa using hlt'
                rw [getD_eq_getElem_of_lt hj_lt_i]
                exact hall_lt_M _ (List.mem_flatten.2 ⟨T'[i], List.getElem_mem (by omega), List.getElem_mem hj_lt_i⟩)
            · simp only [List.getElem_set_ne (Ne.symm hi1r)] at hj ⊢
              by_cases hir : i = r
              · subst hir
                simp only [List.getElem_set_self]
                have hj_old : j < T'[i].length := by
                  have hle := isShape_step hT'.1.1 i
                  rw [rowLen_eq_getElem (by simp; exact hi'), rowLen_eq_getElem (by simp; omega),
                      List.getElem_map, List.getElem_map] at hle; omega
                rw [getD_eq_getElem_of_lt (by simp; omega), List.getElem_append_left hj_old,
                    ← getD_eq_getElem_of_lt hj_old]
                exact hT'.1.2.2.1 i j hi' hj
              · simp only [List.getElem_set_ne (Ne.symm hir)]
                exact hT'.1.2.2.1 i j hi' hj
          refine ⟨⟨⟨hsh_ac, fun row' hrm => ?_, hcol, hnd⟩,
                   hmap_ac, hfin⟩, ?_⟩
          · rcases mem_of_mem_set hrm with hrm' | rfl
            · exact hT'.1.2.1 row' hrm'
            · rw [List.pairwise_append]
              exact ⟨hT'.1.2.1 _ (List.getElem_mem hlt), by simp, fun a ha b hb => by
                simp at hb; subst hb; exact hall_lt_M a (List.mem_flatten.2 ⟨T'[r], List.getElem_mem hlt, ha⟩)⟩
          · unfold removeCorner
            have hrpos : 1 ≤ T'[r].length := hT'.1.1.1 _ (List.mem_map.2 ⟨T'[r], List.getElem_mem hlt, rfl⟩)
            simp only [List.length_set, hlt, ↓reduceDIte, List.getElem_set_self, List.length_append,
                       List.length_singleton, show ¬ (T'[r].length + 1 ≤ 1) by omega, ↓reduceIte,
                       List.dropLast_concat, List.set_set]
            exact List.set_getElem_self hlt
        · have hreq : r = T'.length := by have := hadd.1; omega
          have hac_eq : appendCorner T' r M = T' ++ [[M]] := by
            unfold appendCorner; simp [hreq]
          rw [hac_eq] at hsh_ac hmap_ac ⊢
          have hnd : (T' ++ [[M]]).flatten.Nodup := by
            simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
                       List.nodup_append]
            exact ⟨hT'.1.2.2.2, by simp, fun a ha b hb => by simp at hb; subst hb; exact fun h => hM_not_T' (h ▸ ha)⟩
          have hfin : (T' ++ [[M]]).flatten.toFinset = S := by
            ext z
            simp only [List.flatten_append, List.flatten_cons, List.flatten_nil,
                       List.append_nil, List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
                       Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false,
                       hT'.2.2]
            dsimp only [S']
            simp only [Finset.mem_erase]
            by_cases hzM : z = M
            · subst hzM; simp [hM_mem]
            · simp [hzM]
          have hcol : ∀ i j, (hi : i + 1 < (T' ++ [[M]]).length) →
              (hj : j < (T' ++ [[M]])[i + 1].length) →
              ((T' ++ [[M]])[i]'(by omega)).getD j 0 < (T' ++ [[M]])[i + 1][j] := by
            intro i j hi hj
            by_cases hi1 : i + 1 < T'.length
            · have hget1 : (T' ++ [[M]])[i + 1]'hi = T'[i + 1]'hi1 := List.getElem_append_left hi1
              have hget0 : (T' ++ [[M]])[i]'(by omega) = T'[i]'(by omega) := List.getElem_append_left (by omega)
              have hj' : j < (T'[i + 1]'hi1).length := by simpa [hget1] using hj
              simp only [hget0, hget1]
              exact hT'.1.2.2.1 i j hi1 hj'
            · have hieq : i + 1 = T'.length := by simp at hi; omega
              have hget1 : (T' ++ [[M]])[i + 1]'hi = [M] := by
                rw [List.getElem_append_right (by omega)]
                simp [show i + 1 - T'.length = 0 by omega]
              have hget0 : (T' ++ [[M]])[i]'(by omega) = T'[i]'(by omega) := List.getElem_append_left (by omega)
              have hj' : j < ([M] : List ℕ).length := by simpa [hget1] using hj
              have hj0 : j = 0 := by simp at hj'; omega
              subst hj0
              simp only [hget0, hget1, List.getElem_cons_zero]
              have hipos : 0 < (T'[i]'(by omega)).length :=
                hT'.1.1.1 _ (List.mem_map.2 ⟨T'[i]'(by omega), List.getElem_mem (by omega), rfl⟩)
              rw [getD_eq_getElem_of_lt hipos]
              exact hall_lt_M _ (List.mem_flatten.2 ⟨T'[i]'(by omega), List.getElem_mem (by omega), List.getElem_mem hipos⟩)
          refine ⟨⟨⟨hsh_ac, fun row' hrm => ?_, hcol, hnd⟩,
                   hmap_ac, hfin⟩, ?_⟩
          · rcases List.mem_append.mp hrm with hrm' | hrm'
            · exact hT'.1.2.1 row' hrm'
            · simp at hrm'; subst hrm'; simp
          · unfold removeCorner
            rw [hreq]
            simp only [List.length_append, List.length_singleton, Nat.lt_succ_self, ↓reduceDIte,
                       List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero,
                       le_rfl, ↓reduceIte]
            apply List.ext_getElem (by simp [List.length_eraseIdx])
            intro j hj1 hj2
            rw [List.getElem_eraseIdx_of_lt (h := hj1) hj2, List.getElem_append_left hj2]
      -- Build the equivalence!
      have heq : {T : List (List ℕ) // IsTabOf S lam T} ≃
          Σ r : R, {T' : List (List ℕ) // IsTabOf S' (remBox lam r.1) T'} := by
        refine ⟨fun ⟨T, hT⟩ => ?_, fun ⟨⟨r, hr⟩, ⟨T', hT'⟩⟩ => ?_, ?_, ?_⟩
        · have hex := max_in_tab_corner hT hM_mem hM_max
          have hr_spec := Classical.choose_spec hex
          have hspec := Classical.choose_spec hr_spec
          have hrc := hrem_tab T (Classical.choose hex) hT (Classical.choose hr_spec) hspec.1 hspec.2
          exact ⟨⟨Classical.choose hex, mem_filter.2 ⟨mem_range.2 hspec.1.1, hspec.1⟩⟩,
                 ⟨removeCorner T (Classical.choose hex), hrc.1⟩⟩
        · exact ⟨appendCorner T' r M, (happ_tab r T' (mem_filter.1 hr).2 hT').1⟩
        · intro ⟨T, hT⟩
          apply Subtype.ext
          dsimp only
          have hex := max_in_tab_corner hT hM_mem hM_max
          let r := Classical.choose hex
          have hr_spec := Classical.choose_spec hex
          let hr : r < T.length := Classical.choose hr_spec
          have hspec := Classical.choose_spec hr_spec
          exact (hrem_tab T r hT hr hspec.1 hspec.2).2
        · rintro ⟨⟨r, hr⟩, ⟨T', hT'⟩⟩
          have happ := happ_tab r T' (mem_filter.1 hr).2 hT'
          set T := appendCorner T' r M
          have hex := max_in_tab_corner happ.1 hM_mem hM_max
          let r2 := Classical.choose hex
          have hr2_spec := Classical.choose_spec hex
          let hr2 : r2 < T.length := Classical.choose hr2_spec
          have hspec2 := Classical.choose_spec hr2_spec
          -- Prove r2 = r by Nodup of T.flatten (M appears in both T[r2] and T[r]!)
          have hr2_eq : r2 = r := by
            by_contra hne
            have hM_in_r2 : M ∈ T[r2]'hr2 := by
              rw [← hspec2.2]; exact List.getLast_mem _
            have hr_lt_T : r < T.length := by
              have := (mem_filter.1 hr).2.1; rw [← happ.1.2.1, List.length_map] at this; exact this
            have hM_in_r : M ∈ T[r]'hr_lt_T := by
              dsimp only [T, appendCorner]
              split_ifs with hlt heq
              · simp [List.getElem_set_self]
              · simp [heq]
              · exfalso; have := (addable_remBox_self hsh (mem_filter.1 hr).2).1
                rw [← hT'.2.1, List.length_map] at this; omega
            have hcount : ∀ (L : List (List ℕ)) (i1 i2 : ℕ) (h1 : i1 < L.length) (h2 : i2 < L.length),
                L.flatten.Nodup → i1 ≠ i2 → ∀ z ∈ L[i1], z ∉ L[i2] := by
              intro L
              induction L with
              | nil => intro _ _ h1; simp at h1
              | cons a bs ihL =>
                intro i1 i2 h1 h2 hndL hneL z hz1 hz2
                simp only [List.flatten_cons, List.nodup_append] at hndL
                cases i1 with
                | zero =>
                  cases i2 with
                  | zero => exact hneL rfl
                  | succ i2' => exact hndL.2.2 z hz1 z (List.mem_flatten.2 ⟨bs[i2']'(by simp at h2; omega), List.getElem_mem _, hz2⟩) rfl
                | succ i1' =>
                  cases i2 with
                  | zero => exact hndL.2.2 z hz2 z (List.mem_flatten.2 ⟨bs[i1']'(by simp at h1; omega), List.getElem_mem _, hz1⟩) rfl
                  | succ i2' => exact ihL i1' i2' (by simp at h1; omega) (by simp at h2; omega) hndL.2.1 (by omega) z hz1 hz2
            exact hcount T r2 r hr2 hr_lt_T happ.1.1.2.2.2 hne M hM_in_r2 hM_in_r
          dsimp only
          apply sigma_subtype_ext_sub (p := (· ∈ R)) (q := fun r T' => IsTabOf S' (remBox lam r) T')
          · exact hr2_eq
          · exact (congrArg (removeCorner T) hr2_eq).trans happ.2
      rw [Nat.card_congr heq]
      classical
      have : ∀ r : ℕ, Finite {T' : List (List ℕ) // IsTabOf S' (remBox lam r) T'} :=
        fun r => finite_IsTabOf S' (remBox lam r)
      have : ∀ r : ℕ, Fintype {T' : List (List ℕ) // IsTabOf S' (remBox lam r) T'} :=
        fun r => Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card, Fintype.card_sigma,
          Finset.sum_coe_sort R (fun r => Fintype.card {T' : List (List ℕ) // IsTabOf S' (remBox lam r) T'})]
      apply Finset.sum_congr rfl
      intro r _
      rw [← Nat.card_eq_fintype_card, ih S' (remBox lam r) hS'_card]
    · rw [fShape_eq_zero_of_not_mem hc]
      have hemp : IsEmpty {T : List (List ℕ) // IsTabOf S lam T} := by
        refine ⟨fun ⟨T, hT⟩ => hc ⟨hT.2.1 ▸ hT.1.1, ?_⟩⟩
        rw [← hT.2.1, ← List.length_flatten, ← List.toFinset_card_of_nodup hT.1.2.2.2, hT.2.2, hSc]
      exact Nat.card_eq_zero.2 (Or.inl hemp)

-- ============================================================================
-- Patience Sorting on row 0 of RSK
-- ============================================================================

def row0Fold : List ℕ → List ℕ
  | [] => []
  | x :: xs =>
    let rec go (r : List ℕ) : List ℕ → List ℕ
      | [] => r
      | a :: as => go (bumpRow a r).1 as
    go [] (x :: xs)

lemma row0Fold_concat (l : List ℕ) (x : ℕ) :
    row0Fold (l ++ [x]) = (bumpRow x (row0Fold l)).1 := by
  have hgo : ∀ (r : List ℕ) (xs : List ℕ),
      row0Fold.go r (xs ++ [x]) = (bumpRow x (row0Fold.go r xs)).1 := by
    intro r xs
    induction xs generalizing r with
    | nil => rfl
    | cons a as ih => simp only [List.cons_append, row0Fold.go]; exact ih _
  cases l with
  | nil => rfl
  | cons a as => simpa [row0Fold] using hgo [] (a :: as)

lemma rsRun_headD_eq_row0Fold (l : List ℕ) :
    (rsRun l).1.headD [] = row0Fold l := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs x ih =>
    rw [rsRun_concat, row0Fold_concat, ← ih]
    cases hT : (rsRun xs).1 with
    | nil => simp [rsInsert, bumpRow]
    | cons row rows =>
      simp only [rsInsert, List.headD_cons]
      cases hbr : bumpRow x row with
      | mk row' opt => cases opt <;> simp

def IsIncSubseq (l : List ℕ) (m : ℕ) (last : ℕ) : Prop :=
  ∃ f : Fin m → Fin l.length, StrictMono f ∧ StrictMono (fun i => l[f i]) ∧
    ∀ hm : 0 < m, l[f ⟨m - 1, by omega⟩] = last

lemma patience_sorting_inv (l : List ℕ) (hnd : l.Nodup) :
    (row0Fold l).Pairwise (· < ·) ∧
    (∀ j, (hj : j < (row0Fold l).length) → IsIncSubseq l (j + 1) ((row0Fold l)[j]'hj)) ∧
    (∀ m last, 0 < m → IsIncSubseq l m last →
      ∃ hm : m - 1 < (row0Fold l).length, (row0Fold l)[m - 1]'hm ≤ last) := by
  induction l using List.reverseRecOn with
  | nil =>
    refine ⟨by simp [row0Fold], fun j hj => by simp [row0Fold] at hj, fun m last hm hinc => ?_⟩
    rcases hinc with ⟨f, _, _, _⟩
    exact Fin.elim0 (f ⟨0, hm⟩)
  | append_singleton xs x ih =>
    have hnd_xs : xs.Nodup := (List.nodup_append.1 hnd).1
    have hx_not : x ∉ xs := fun h => (List.nodup_append.1 hnd).2.2 x h x (by simp) rfl
    obtain ⟨hinc_r, hex_r, hmin_r⟩ := ih hnd_xs
    have hx_not_r : x ∉ row0Fold xs := by
      intro hmem
      obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hmem
      obtain ⟨f, _, _, hlast⟩ := hex_r j hj
      have h1 := hlast (by omega)
      rw [hjeq] at h1
      exact hx_not (h1 ▸ List.getElem_mem _)
    rw [row0Fold_concat]
    cases hbr : bumpRow x (row0Fold xs) with
    | mk r' opt =>
      have hlift : ∀ m last, IsIncSubseq xs m last → IsIncSubseq (xs ++ [x]) m last := by
        rintro m last ⟨f, hf, hsf, hl⟩
        refine ⟨fun i => ⟨(f i).val, by simp⟩, fun i j hij => hf hij, fun i j hij => ?_, fun hm => ?_⟩
        · simp only [Fin.getElem_fin, List.getElem_append_left (f _).isLt]; exact hsf hij
        · simp only [Fin.getElem_fin, List.getElem_append_left (f _).isLt]; exact hl hm
      cases opt with
      | none =>
        dsimp only
        obtain ⟨hr'_eq, hall_lt, hr'_inc⟩ := bumpRow_none_spec hinc_r hx_not_r hbr
        subst hr'_eq
        refine ⟨hr'_inc, ?_, ?_⟩
        · intro j hj
          by_cases hjl : j < (row0Fold xs).length
          · rw [List.getElem_append_left hjl]
            exact hlift (j + 1) _ (hex_r j hjl)
          · have hjeq : j = (row0Fold xs).length := by simp at hj; omega
            subst hjeq
            rw [List.getElem_append_right le_rfl]
            simp only [Nat.sub_self, List.getElem_cons_zero]
            cases hlen0 : (row0Fold xs).length with
            | zero =>
              refine ⟨fun _ => ⟨xs.length, by simp⟩, fun i j hij => by omega, fun i j hij => by omega, ?_⟩
              intro _; simp
            | succ k =>
              obtain ⟨f, hf, hsf, hl⟩ := hex_r k (by omega)
              have hlast_lt : (row0Fold xs)[k]'(by omega) < x := hall_lt _ (List.getElem_mem (by omega))
              refine ⟨fun i : Fin (k + 2) =>
                if hi : i.val < k + 1 then ⟨(f ⟨i.val, hi⟩).val, by simp⟩
                else ⟨xs.length, by simp⟩, ?_, ?_, ?_⟩
              · intro i1 i2 h12
                by_cases h2 : i2.val < k + 1
                · have h1 : i1.val < k + 1 := by omega
                  simp only [h1, h2, ↓reduceDIte]; exact hf h12
                · have h1 : i1.val < k + 1 := by omega
                  simp only [h1, h2, ↓reduceDIte]; exact (f ⟨i1.val, h1⟩).isLt
              · intro i1 i2 h12
                by_cases h2 : i2.val < k + 1
                · have h1 : i1.val < k + 1 := by omega
                  simp only [h1, h2, ↓reduceDIte, Fin.getElem_fin, List.getElem_append_left (f _).isLt]
                  exact hsf h12
                · have h1 : i1.val < k + 1 := by omega
                  simp only [h1, h2, ↓reduceDIte, Fin.getElem_fin, List.getElem_append_left (f _).isLt,
                             List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]
                  have hle_last : xs[f ⟨i1.val, h1⟩] ≤ xs[f ⟨k, by omega⟩] := by
                    by_cases he : i1.val = k
                    · have hfeq' : (⟨i1.val, h1⟩ : Fin (k + 1)) = ⟨k, by omega⟩ := Fin.ext he
                      exact le_of_eq (congrArg (fun idx : Fin (k + 1) => xs[f idx]) hfeq')
                    · exact le_of_lt (hsf (Fin.lt_def.2 (by dsimp only; omega)))
                  have := hl (by omega)
                  simp only [Nat.add_sub_cancel, Fin.getElem_fin] at hle_last this
                  omega
              · intro _; simp
        · intro m last hm ⟨f, hf, hsf, hl⟩
          by_cases hlast_old : (f ⟨m - 1, by omega⟩).val < xs.length
          · have hall_old : ∀ i : Fin m, (f i).val < xs.length := by
              intro i
              by_cases hie : i.val = m - 1
              · have : i = ⟨m - 1, by omega⟩ := Fin.ext hie; rw [this]; exact hlast_old
              · have hilt : i < ⟨m - 1, by omega⟩ := Fin.lt_def.2 (by have := i.isLt; dsimp only; omega)
                exact lt_trans (hf hilt) hlast_old
            have hinc_old : IsIncSubseq xs m last := by
              refine ⟨fun i => ⟨(f i).val, hall_old i⟩, fun i j hij => hf hij, fun i j hij => ?_, fun hm' => ?_⟩
              · have := hsf hij; simpa only [Fin.getElem_fin, List.getElem_append_left (hall_old _)] using this
              · have := hl hm'; simpa only [Fin.getElem_fin, List.getElem_append_left (hall_old _)] using this
            obtain ⟨hm', hle'⟩ := hmin_r m last hm hinc_old
            refine ⟨by simp; omega, ?_⟩
            rw [List.getElem_append_left hm']; exact hle'
          · have hfeq : (f ⟨m - 1, by omega⟩).val = xs.length := by
              have := (f ⟨m - 1, by omega⟩).isLt; simp at this; omega
            have hlast_x : last = x := by
              have := hl hm
              simp only [Fin.getElem_fin, hfeq, List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero] at this
              exact this.symm
            subst hlast_x
            cases m with
            | zero => omega
            | succ m' =>
              cases m' with
              | zero =>
                refine ⟨by simp, ?_⟩
                by_cases hlen0 : (row0Fold xs).length = 0
                · simp [hlen0]
                · rw [List.getElem_append_left (by omega)]
                  exact le_of_lt (hall_lt _ (List.getElem_mem (by omega)))
              | succ m'' =>
                simp only [Nat.add_sub_cancel] at hfeq
                have hall_pre : ∀ i : Fin (m'' + 1), (f ⟨i.val, by omega⟩).val < xs.length := fun i => by
                  have hlt : (f ⟨i.val, by omega⟩).val < (f ⟨m'' + 1, by omega⟩).val :=
                    hf (Fin.lt_def.2 (by dsimp only; exact i.isLt))
                  omega
                have hinc_pre : IsIncSubseq xs (m'' + 1) (xs[(f ⟨m'', by omega⟩).val]'(hall_pre ⟨m'', by omega⟩)) := by
                  refine ⟨fun i => ⟨(f ⟨i.val, by omega⟩).val, hall_pre i⟩,
                          fun i j hij => hf hij, fun i j hij => ?_, fun _ => rfl⟩
                  have := hsf (show (⟨i.val, by omega⟩ : Fin (m'' + 2)) < ⟨j.val, by omega⟩ from hij)
                  simpa only [Fin.getElem_fin, List.getElem_append_left (hall_pre _)] using this
                obtain ⟨hm', hle'⟩ := hmin_r (m'' + 1) _ (by omega) hinc_pre
                simp only [Nat.add_sub_cancel] at hm' hle' ⊢
                refine ⟨by simp; omega, ?_⟩
                by_cases hlt_r : m'' + 1 < (row0Fold xs).length
                · rw [List.getElem_append_left hlt_r]
                  exact le_of_lt (hall_lt _ (List.getElem_mem hlt_r))
                · have heq_r : m'' + 1 = (row0Fold xs).length := by omega
                  have hget_last : (row0Fold xs ++ [last])[m'' + 1]'(by simp; omega) = last := by
                    rw [List.getElem_append_right (by omega)]
                    simp [show m'' + 1 - (row0Fold xs).length = 0 by omega]
                  rw [hget_last]
      | some y =>
        dsimp only
        obtain ⟨idx, hidx, hget_y, hset_r', hxy, hr'_inc, hlt_before, _, _⟩ :=
          bumpRow_some_spec hinc_r hx_not_r hbr
        subst hset_r'
        refine ⟨hr'_inc, ?_, ?_⟩
        · intro j hj
          by_cases hje : j = idx
          · subst hje
            simp only [List.getElem_set_self]
            cases j with
            | zero =>
              refine ⟨fun _ => ⟨xs.length, by simp⟩, fun i j hij => by omega, fun i j hij => by omega, fun _ => by simp⟩
            | succ k =>
              obtain ⟨f, hf, hsf, hl⟩ := hex_r k (by omega)
              have hlt_x : (row0Fold xs)[k]'(by omega) < x := hlt_before k (by omega) (by omega)
              refine ⟨fun i : Fin (k + 2) =>
                if hi : i.val < k + 1 then ⟨(f ⟨i.val, hi⟩).val, by simp⟩
                else ⟨xs.length, by simp⟩, ?_, ?_, ?_⟩
              · intro i1 i2 h12
                by_cases h2 : i2.val < k + 1
                · have h1 : i1.val < k + 1 := by omega
                  simp only [h1, h2, ↓reduceDIte]; exact hf h12
                · have h1 : i1.val < k + 1 := by omega
                  simp only [h1, h2, ↓reduceDIte]; exact (f ⟨i1.val, h1⟩).isLt
              · intro i1 i2 h12
                by_cases h2 : i2.val < k + 1
                · have h1 : i1.val < k + 1 := by omega
                  simp only [h1, h2, ↓reduceDIte, Fin.getElem_fin, List.getElem_append_left (f _).isLt]
                  exact hsf h12
                · have h1 : i1.val < k + 1 := by omega
                  simp only [h1, h2, ↓reduceDIte, Fin.getElem_fin, List.getElem_append_left (f _).isLt,
                             List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]
                  have hle_last : xs[f ⟨i1.val, h1⟩] ≤ xs[f ⟨k, by omega⟩] := by
                    by_cases he : i1.val = k
                    · have hfeq' : (⟨i1.val, h1⟩ : Fin (k + 1)) = ⟨k, by omega⟩ := Fin.ext he
                      exact le_of_eq (congrArg (fun idx : Fin (k + 1) => xs[f idx]) hfeq')
                    · exact le_of_lt (hsf (Fin.lt_def.2 (by dsimp only; omega)))
                  have := hl (by omega)
                  simp only [Nat.add_sub_cancel, Fin.getElem_fin] at hle_last this
                  omega
              · intro _; simp
          · rw [List.getElem_set_ne (Ne.symm hje)]
            exact hlift (j + 1) _ (hex_r j (by simpa using hj))
        · intro m last hm ⟨f, hf, hsf, hl⟩
          by_cases hlast_old : (f ⟨m - 1, by omega⟩).val < xs.length
          · have hall_old : ∀ i : Fin m, (f i).val < xs.length := by
              intro i
              by_cases hie : i.val = m - 1
              · have : i = ⟨m - 1, by omega⟩ := Fin.ext hie; rw [this]; exact hlast_old
              · have hilt : i < ⟨m - 1, by omega⟩ := Fin.lt_def.2 (by have := i.isLt; dsimp only; omega)
                exact lt_trans (hf hilt) hlast_old
            have hinc_old : IsIncSubseq xs m last := by
              refine ⟨fun i => ⟨(f i).val, hall_old i⟩, fun i j hij => hf hij, fun i j hij => ?_, fun hm' => ?_⟩
              · have := hsf hij; simpa only [Fin.getElem_fin, List.getElem_append_left (hall_old _)] using this
              · have := hl hm'; simpa only [Fin.getElem_fin, List.getElem_append_left (hall_old _)] using this
            obtain ⟨hm', hle'⟩ := hmin_r m last hm hinc_old
            refine ⟨by simp; exact hm', ?_⟩
            by_cases hje : idx = m - 1
            · subst hje; simp; omega
            · rw [List.getElem_set_ne hje]; exact hle'
          · have hfeq : (f ⟨m - 1, by omega⟩).val = xs.length := by
              have := (f ⟨m - 1, by omega⟩).isLt; simp at this; omega
            have hlast_x : last = x := by
              have := hl hm
              simp only [Fin.getElem_fin, hfeq, List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero] at this
              exact this.symm
            subst hlast_x
            cases m with
            | zero => omega
            | succ m' =>
              cases m' with
              | zero =>
                refine ⟨by simp; omega, ?_⟩
                simp only [Nat.add_sub_cancel]
                by_cases hidx0 : idx = 0
                · subst hidx0; simp
                · rw [List.getElem_set_ne hidx0]
                  exact le_of_lt (hlt_before 0 (by omega) (by omega))
              | succ m'' =>
                simp only [Nat.add_sub_cancel] at hfeq
                have hall_pre : ∀ i : Fin (m'' + 1), (f ⟨i.val, by omega⟩).val < xs.length := fun i => by
                  have hlt : (f ⟨i.val, by omega⟩).val < (f ⟨m'' + 1, by omega⟩).val :=
                    hf (Fin.lt_def.2 (by dsimp only; exact i.isLt))
                  omega
                have hpre_lt_x : xs[(f ⟨m'', by omega⟩).val]'(hall_pre ⟨m'', by omega⟩) < last := by
                  have hlt := hsf (show (⟨m'', by omega⟩ : Fin (m'' + 2)) < ⟨m'' + 1, by omega⟩ by exact Fin.lt_def.2 (by dsimp only; omega))
                  simp only [Fin.getElem_fin, List.getElem_append_left (hall_pre ⟨m'', by omega⟩), hfeq,
                             List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero] at hlt
                  exact hlt
                have hinc_pre : IsIncSubseq xs (m'' + 1) (xs[(f ⟨m'', by omega⟩).val]'(hall_pre ⟨m'', by omega⟩)) := by
                  refine ⟨fun i => ⟨(f ⟨i.val, by omega⟩).val, hall_pre i⟩,
                          fun i j hij => hf hij, fun i j hij => ?_, fun _ => rfl⟩
                  have := hsf (show (⟨i.val, by omega⟩ : Fin (m'' + 2)) < ⟨j.val, by omega⟩ from hij)
                  simpa only [Fin.getElem_fin, List.getElem_append_left (hall_pre _)] using this
                obtain ⟨hm', hle'⟩ := hmin_r (m'' + 1) _ (by omega) hinc_pre
                simp only [Nat.add_sub_cancel] at hm' hle' ⊢
                have hm''_lt_idx : m'' < idx := by
                  by_contra hge
                  have hyle : y ≤ (row0Fold xs)[m'']'hm' := by
                    rw [← hget_y]
                    by_cases he : idx = m''
                    · subst he; exact le_rfl
                    · exact le_of_lt ((List.pairwise_iff_getElem.1 hinc_r) idx m'' hidx hm' (by omega))
                  omega
                refine ⟨by simp; omega, ?_⟩
                by_cases hje : idx = m'' + 1
                · subst hje; simp
                · rw [List.getElem_set_ne hje]
                  exact le_of_lt (hlt_before (m'' + 1) (by omega) (by omega))

-- Connect OMA.S_oeis_a269021.a n to BZ (2 * n) n!
def permToList {N : ℕ} (σ : Equiv.Perm (Fin N)) : List ℕ :=
  List.ofFn fun i : Fin N => (σ i).val

lemma permToList_spec {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    (permToList σ).length = N ∧ (permToList σ).Nodup ∧ (permToList σ).toFinset = Finset.range N := by
  refine ⟨by simp [permToList], ?_, ?_⟩
  · unfold permToList
    rw [List.nodup_ofFn]
    intro i j heq
    exact σ.injective (Fin.ext heq)
  · ext x
    simp only [permToList, List.mem_toFinset, List.mem_ofFn, Finset.mem_range]
    constructor
    · rintro ⟨i, rfl⟩; exact (σ i).isLt
    · intro hx; exact ⟨σ.symm ⟨x, hx⟩, by simp⟩

lemma exists_inc_subseq_iff_row0 {N k : ℕ} (σ : Equiv.Perm (Fin N)) :
    (∃ s : Fin k → Fin N, StrictMono s ∧ StrictMono (σ ∘ s)) ↔
    k ≤ rowLen ((rsRun (permToList σ)).1.map List.length) 0 := by
  have hrow0 : rowLen ((rsRun (permToList σ)).1.map List.length) 0 = (row0Fold (permToList σ)).length := by
    rw [← rsRun_headD_eq_row0Fold]
    cases (rsRun (permToList σ)).1 with
    | nil => rfl
    | cons r _ => rfl
  rw [hrow0]
  obtain ⟨hlen, hnd, _⟩ := permToList_spec σ
  obtain ⟨_, hex, hmin⟩ := patience_sorting_inv (permToList σ) hnd
  constructor
  · rintro ⟨s, hs, hss⟩
    cases k with
    | zero => exact Nat.zero_le _
    | succ k' =>
      have hinc : IsIncSubseq (permToList σ) (k' + 1) (σ (s ⟨k', by omega⟩)).val := by
        refine ⟨fun i => ⟨(s i).val, by rw [hlen]; exact (s i).isLt⟩, fun i j hij => hs hij,
                fun i j hij => ?_, fun _ => ?_⟩
        · simp only [permToList, Fin.getElem_fin, List.getElem_ofFn]; exact hss hij
        · simp only [permToList, Fin.getElem_fin, List.getElem_ofFn, Nat.add_sub_cancel]
      obtain ⟨hm, _⟩ := hmin (k' + 1) _ (by omega) hinc
      omega
  · intro hle
    cases k with
    | zero => exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    | succ k' =>
      obtain ⟨f, hf, hsf, _⟩ := hex k' (by omega)
      refine ⟨fun i => ⟨(f i).val, by have := (f i).isLt; omega⟩, fun i j hij => hf hij, fun i j hij => ?_⟩
      have hfi : (f i).val < (List.ofFn fun m => (σ m).val).length := by
        have := (f i).isLt; simpa [permToList] using this
      have hfj : (f j).val < (List.ofFn fun m => (σ m).val).length := by
        have := (f j).isLt; simpa [permToList] using this
      have h1 : (List.ofFn fun m => (σ m).val)[(f i).val]'hfi <
                (List.ofFn fun m => (σ m).val)[(f j).val]'hfj := hsf hij
      rw [List.getElem_ofFn, List.getElem_ofFn] at h1
      exact h1

lemma card_filter_row0_eq (N k : ℕ) :
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin N) =>
      rowLen ((rsRun (permToList σ)).1.map List.length) 0 = k)).card = aShape N k := by
  classical
  -- Bijection between {σ // rowLen = k} and Σ lam ∈ (Part N).filter (rowLen · 0 = k), TabOf × Chain!
  let S := Finset.range N
  let P_k := (Part N).filter (fun lam => rowLen lam 0 = k)
  -- Helper: recover Perm (Fin N) from a Nodup list of length N with toFinset = range N
  let listToPerm (l : List ℕ) (hlen : l.length = N) (hnd : l.Nodup) (hfin : l.toFinset = S) :
      Equiv.Perm (Fin N) :=
    Equiv.ofBijective (fun i : Fin N => ⟨l[i.val]'(by omega), by
      have : l[i.val]'(by omega) ∈ S := by rw [← hfin, List.mem_toFinset]; exact List.getElem_mem _
      exact Finset.mem_range.1 this⟩) <| by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨fun i j heq => ?_, rfl⟩
      have hget : l[i.val]'(by omega) = l[j.val]'(by omega) := congrArg Fin.val heq
      rw [List.nodup_iff_injective_getElem] at hnd
      have hfin_eq : (⟨i.val, by omega⟩ : Fin l.length) = ⟨j.val, by omega⟩ := hnd hget
      exact Fin.ext (congrArg (@Fin.val l.length) hfin_eq)
  have hperm_left : ∀ (σ : Equiv.Perm (Fin N)),
      listToPerm (permToList σ) (permToList_spec σ).1 (permToList_spec σ).2.1 (permToList_spec σ).2.2 = σ := by
    intro σ; ext i; simp [listToPerm, permToList]
  have hperm_right : ∀ (l : List ℕ) (hlen : l.length = N) (hnd : l.Nodup) (hfin : l.toFinset = S),
      permToList (listToPerm l hlen hnd hfin) = l := by
    intro l hlen hnd hfin
    apply List.ext_getElem (by simp [permToList, hlen])
    intro i hi1 hi2; simp [permToList, listToPerm]
  have heq : {σ : Equiv.Perm (Fin N) // rowLen ((rsRun (permToList σ)).1.map List.length) 0 = k} ≃
      Σ lam : P_k, {T : List (List ℕ) // IsTabOf S lam.1 T} × {q : List ℕ // IsChain N lam.1 q} := by
    refine ⟨fun ⟨σ, hσ⟩ => ?_, fun ⟨⟨lam, hlam⟩, ⟨T, hT⟩, ⟨q, hq⟩⟩ => ?_, ?_, ?_⟩
    · have hspec := rsRun_spec (permToList σ) (permToList_spec σ).2.1
      have hlam_mem : (rsRun (permToList σ)).1.map List.length ∈ P_k := by
        rw [mem_filter, mem_Part]
        refine ⟨⟨hspec.1.1.1, ?_⟩, hσ⟩
        rw [← List.length_flatten, ← List.toFinset_card_of_nodup hspec.1.1.2.2.2,
            hspec.1.2.2, (permToList_spec σ).2.2, Finset.card_range]
      refine ⟨⟨_, hlam_mem⟩, ⟨(rsRun (permToList σ)).1, ?_⟩, ⟨(rsRun (permToList σ)).2, ?_⟩⟩
      · simpa [(permToList_spec σ).2.2] using hspec.1
      · simpa [(permToList_spec σ).1] using hspec.2.1
    · have hun := rsUnrun_spec hT hq
      let σ := listToPerm (rsUnrun T q) hun.1 hun.2.1 hun.2.2.1
      refine ⟨σ, ?_⟩
      have h1 : permToList σ = rsUnrun T q := hperm_right (rsUnrun T q) hun.1 hun.2.1 hun.2.2.1
      rw [h1, hun.2.2.2, hT.2.1]
      exact (mem_filter.1 hlam).2
    · intro ⟨σ, hσ⟩
      apply Subtype.ext
      dsimp only
      have hun := (rsRun_spec (permToList σ) (permToList_spec σ).2.1).2.2
      ext i
      simp only [listToPerm, Equiv.ofBijective_apply]
      have hi_len : i.val < (permToList σ).length := by rw [(permToList_spec σ).1]; exact i.isLt
      have : (rsUnrun (rsRun (permToList σ)).1 (rsRun (permToList σ)).2)[i.val]'(by rw [hun]; exact hi_len) =
          (permToList σ)[i.val]'hi_len := by congr 1
      simp only [permToList, List.getElem_ofFn] at this
      exact this
    · rintro ⟨⟨lam, hlam⟩, ⟨T, hT⟩, ⟨q, hq⟩⟩
      have hun := rsUnrun_spec hT hq
      have h1 : permToList (listToPerm (rsUnrun T q) hun.1 hun.2.1 hun.2.2.1) = rsUnrun T q :=
        hperm_right (rsUnrun T q) hun.1 hun.2.1 hun.2.2.1
      have hlam_eq : (rsRun (permToList (listToPerm (rsUnrun T q) hun.1 hun.2.1 hun.2.2.1))).1.map List.length = lam := by
        rw [h1, hun.2.2.2, hT.2.1]
      apply sigma_subtype_ext_prod
      · exact hlam_eq
      · dsimp only; rw [h1, hun.2.2.2]
      · dsimp only; rw [h1, hun.2.2.2]
  have hcard : Nat.card {σ : Equiv.Perm (Fin N) // rowLen ((rsRun (permToList σ)).1.map List.length) 0 = k} =
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin N) =>
        rowLen ((rsRun (permToList σ)).1.map List.length) 0 = k)).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [← hcard, Nat.card_congr heq]
  -- Evaluate Nat.card of Sigma over P_k using card_IsTabOf and card_IsChain!
  have hS_card : S.card = N := Finset.card_range N
  have : ∀ lam : List ℕ,
      Finite ({T : List (List ℕ) // IsTabOf S lam T} × {q : List ℕ // IsChain N lam q}) := fun lam => by
    have := finite_IsTabOf S lam
    have := finite_IsChain N lam
    infer_instance
  have : ∀ lam : List ℕ,
      Fintype ({T : List (List ℕ) // IsTabOf S lam T} × {q : List ℕ // IsChain N lam q}) :=
    fun lam => Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma,
      Finset.sum_coe_sort P_k (fun lam => Fintype.card ({T : List (List ℕ) // IsTabOf S lam T} × {q : List ℕ // IsChain N lam q}))]
  unfold aShape
  apply Finset.sum_congr rfl
  intro lam _
  rw [← Nat.card_eq_fintype_card, Nat.card_prod, card_IsTabOf N S lam hS_card, card_IsChain N lam, sq]

lemma a_eq_BZ (n : ℕ) : (OMA.S_oeis_a269021.a n : ℤ) = BZ (2 * n) n := by
  classical
  unfold OMA.S_oeis_a269021.a BZ aZ
  have hfilt : (Finset.univ.filter (fun σ : Equiv.Perm (Fin (2 * n)) =>
        ∃ s : Fin n → Fin (2 * n), StrictMono s ∧ StrictMono (σ ∘ s))) =
      (Finset.Icc n (2 * n)).biUnion (fun k =>
        Finset.univ.filter (fun σ : Equiv.Perm (Fin (2 * n)) =>
          rowLen ((rsRun (permToList σ)).1.map List.length) 0 = k)) := by
    ext σ
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_Icc, exists_inc_subseq_iff_row0]
    constructor
    · intro hle
      refine ⟨rowLen ((rsRun (permToList σ)).1.map List.length) 0, ⟨hle, ?_⟩, rfl⟩
      have hspec := rsRun_spec (permToList σ) (permToList_spec σ).2.1
      have hsum : ((rsRun (permToList σ)).1.map List.length).sum = 2 * n := by
        rw [← List.length_flatten, ← List.toFinset_card_of_nodup hspec.1.1.2.2.2,
            hspec.1.2.2, (permToList_spec σ).2.2, Finset.card_range]
      have := rowLen_le_sum (lam := (rsRun (permToList σ)).1.map List.length) 0
      omega
    · rintro ⟨k, ⟨hk, _⟩, heq⟩; omega
  rw [hfilt, Finset.card_biUnion]
  · rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [card_filter_row0_eq (2 * n) k]
  · intro k1 _ k2 _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro σ h1 h2
    simp only [mem_filter] at h1 h2
    exact hne (h1.2.symm.trans h2.2)

-- Part 6: 26-equation polynomial certificate for Kauers-Koutschan recurrence
def certP0 (n : ℤ) : ℤ := (284995584000 : ℤ) + (3631064371200 : ℤ) * n + (21165401802240 : ℤ) * n^2 + (75610724728320 : ℤ) * n^3 + (186597042557056 : ℤ) * n^4 + (339396139400192 : ℤ) * n^5 + (473426762674112 : ℤ) * n^6 + (519825085490176 : ℤ) * n^7 + (457235138766720 : ℤ) * n^8 + (325975562073344 : ℤ) * n^9 + (189748430823936 : ℤ) * n^10 + (90520111835904 : ℤ) * n^11 + (35408505356800 : ℤ) * n^12 + (11326396924672 : ℤ) * n^13 + (2944361279552 : ℤ) * n^14 + (615525242624 : ℤ) * n^15 + (101821159936 : ℤ) * n^16 + (13006841856 : ℤ) * n^17 + (1235624960 : ℤ) * n^18 + (82046976 : ℤ) * n^19 + (3391488 : ℤ) * n^20 + (65536 : ℤ) * n^21
def certP1 (n : ℤ) : ℤ := (284995584000 : ℤ) * n + (3346068787200 : ℤ) * n^2 + (17819333015040 : ℤ) * n^3 + (57791391713280 : ℤ) * n^4 + (128805650843776 : ℤ) * n^5 + (210590488556416 : ℤ) * n^6 + (262836274117696 : ℤ) * n^7 + (256988811372480 : ℤ) * n^8 + (200246327394240 : ℤ) * n^9 + (125729234679104 : ℤ) * n^10 + (64019196144832 : ℤ) * n^11 + (26500915691072 : ℤ) * n^12 + (8907589665728 : ℤ) * n^13 + (2418807258944 : ℤ) * n^14 + (525554020608 : ℤ) * n^15 + (89971222016 : ℤ) * n^16 + (11849937920 : ℤ) * n^17 + (1156903936 : ℤ) * n^18 + (78721024 : ℤ) * n^19 + (3325952 : ℤ) * n^20 + (65536 : ℤ) * n^21
def certP2 (n : ℤ) : ℤ := (407804544000 : ℤ) + (2507664258000 : ℤ) * n + (4932250651080 : ℤ) * n^2 + (-3661394995512 : ℤ) * n^3 + (-40406443764312 : ℤ) * n^4 + (-105333606582468 : ℤ) * n^5 + (-168091067732268 : ℤ) * n^6 + (-190951257242252 : ℤ) * n^7 + (-163925452002196 : ℤ) * n^8 + (-109638480885804 : ℤ) * n^9 + (-58098371155228 : ℤ) * n^10 + (-24602797035996 : ℤ) * n^11 + (-8347889102644 : ℤ) * n^12 + (-2263838686848 : ℤ) * n^13 + (-486833923872 : ℤ) * n^14 + (-81845445312 : ℤ) * n^15 + (-10511894848 : ℤ) * n^16 + (-994193920 : ℤ) * n^17 + (-65110016 : ℤ) * n^18 + (-2629632 : ℤ) * n^19 + (-49152 : ℤ) * n^20
def certP3 (n : ℤ) : ℤ := (407804544000 : ℤ) + (2721410946000 : ℤ) * n + (7156806657480 : ℤ) * n^2 + (6713280458568 : ℤ) * n^3 + (-11127140386392 : ℤ) * n^4 + (-48766954802916 : ℤ) * n^5 + (-88157982830092 : ℤ) * n^6 + (-104961628959676 : ℤ) * n^7 + (-91678047881316 : ℤ) * n^8 + (-61443766178220 : ℤ) * n^9 + (-32315114984828 : ℤ) * n^10 + (-13485009636204 : ℤ) * n^11 + (-4481435231908 : ℤ) * n^12 + (-1183383733280 : ℤ) * n^13 + (-246297424672 : ℤ) * n^14 + (-39804252352 : ℤ) * n^15 + (-4875353152 : ℤ) * n^16 + (-435405824 : ℤ) * n^17 + (-26580992 : ℤ) * n^18 + (-983040 : ℤ) * n^19 + (-16384 : ℤ) * n^20
def certP4 (n : ℤ) : ℤ := (116515584000 : ℤ) + (555672924000 : ℤ) * n + (552704904480 : ℤ) * n^2 + (-2409695771032 : ℤ) * n^3 + (-9989719632184 : ℤ) * n^4 + (-19298337367296 : ℤ) * n^5 + (-24474601933220 : ℤ) * n^6 + (-22522215753804 : ℤ) * n^7 + (-15755011231228 : ℤ) * n^8 + (-8592716209332 : ℤ) * n^9 + (-3705132968396 : ℤ) * n^10 + (-1271194720268 : ℤ) * n^11 + (-347119024620 : ℤ) * n^12 + (-75016758540 : ℤ) * n^13 + (-12672481744 : ℤ) * n^14 + (-1637827504 : ℤ) * n^15 + (-156322496 : ℤ) * n^16 + (-10374912 : ℤ) * n^17 + (-427008 : ℤ) * n^18 + (-8192 : ℤ) * n^19
def certP5 (n : ℤ) : ℤ := (-138821760000 : ℤ) + (-852961472400 : ℤ) * n + (-2020836428120 : ℤ) * n^2 + (-1480387260704 : ℤ) * n^3 + (3665812144480 : ℤ) * n^4 + (12747527142556 : ℤ) * n^5 + (20469220130392 : ℤ) * n^6 + (21906090380064 : ℤ) * n^7 + (17188789779880 : ℤ) * n^8 + (10299801053032 : ℤ) * n^9 + (4808104869232 : ℤ) * n^10 + (1764115209104 : ℤ) * n^11 + (509333411960 : ℤ) * n^12 + (115078561356 : ℤ) * n^13 + (20088121616 : ℤ) * n^14 + (2649595824 : ℤ) * n^15 + (254599936 : ℤ) * n^16 + (16754176 : ℤ) * n^17 + (671744 : ℤ) * n^18 + (12288 : ℤ) * n^19
def certP6 (n : ℤ) : ℤ := (-52555260000 : ℤ) + (-307752320400 : ℤ) * n + (-700319188020 : ℤ) * n^2 + (-531748457334 : ℤ) * n^3 + (938375041690 : ℤ) * n^4 + (3232040770001 : ℤ) * n^5 + (4789567594453 : ℤ) * n^6 + (4630452072138 : ℤ) * n^7 + (3229537118070 : ℤ) * n^8 + (1693180178479 : ℤ) * n^9 + (679819292803 : ℤ) * n^10 + (210322565884 : ℤ) * n^11 + (49980186252 : ℤ) * n^12 + (9010842912 : ℤ) * n^13 + (1203733120 : ℤ) * n^14 + (114445120 : ℤ) * n^15 + (7224064 : ℤ) * n^16 + (265216 : ℤ) * n^17 + (4096 : ℤ) * n^18
def certP7 (n : ℤ) : ℤ := (-20189820000 : ℤ) + (-126133130400 : ℤ) * n + (-323294965020 : ℤ) * n^2 + (-366761152494 : ℤ) * n^3 + (74887376842 : ℤ) * n^4 + (909443574701 : ℤ) * n^5 + (1567458315673 : ℤ) * n^6 + (1614359804278 : ℤ) * n^7 + (1164488417002 : ℤ) * n^8 + (621531606179 : ℤ) * n^9 + (251166667607 : ℤ) * n^10 + (77388070760 : ℤ) * n^11 + (18097401224 : ℤ) * n^12 + (3160449280 : ℤ) * n^13 + (399331696 : ℤ) * n^14 + (34470208 : ℤ) * n^15 + (1816832 : ℤ) * n^16 + (44032 : ℤ) * n^17
def certP8 (n : ℤ) : ℤ := (-6761973600 : ℤ) + (-35092532112 : ℤ) * n + (-65620119924 : ℤ) * n^2 + (-17843226882 : ℤ) * n^3 + (151967076936 : ℤ) * n^4 + (347370823331 : ℤ) * n^5 + (421828737644 : ℤ) * n^6 + (344046376737 : ℤ) * n^7 + (202967827352 : ℤ) * n^8 + (89462625913 : ℤ) * n^9 + (29873941724 : ℤ) * n^10 + (7574139757 : ℤ) * n^11 + (1446702460 : ℤ) * n^12 + (204273768 : ℤ) * n^13 + (20600688 : ℤ) * n^14 + (1396288 : ℤ) * n^15 + (56576 : ℤ) * n^16 + (1024 : ℤ) * n^17
def certP9 (n : ℤ) : ℤ := (3649113600 : ℤ) + (21365589312 : ℤ) * n + (50061562656 : ℤ) * n^2 + (46712687388 : ℤ) * n^3 + (-31722190406 : ℤ) * n^4 + (-151824474426 : ℤ) * n^5 + (-223876486555 : ℤ) * n^6 + (-204389896131 : ℤ) * n^7 + (-130850064646 : ℤ) * n^8 + (-61458428934 : ℤ) * n^9 + (-21542401013 : ℤ) * n^10 + (-5640632277 : ℤ) * n^11 + (-1089232436 : ℤ) * n^12 + (-150628644 : ℤ) * n^13 + (-14106544 : ℤ) * n^14 + (-800448 : ℤ) * n^15 + (-20736 : ℤ) * n^16
def certP10 (n : ℤ) : ℤ := (478526400 : ℤ) + (2620492488 : ℤ) * n + (5569692804 : ℤ) * n^2 + (4003386516 : ℤ) * n^3 + (-5700166128 : ℤ) * n^4 + (-17762023542 : ℤ) * n^5 + (-22596584451 : ℤ) * n^6 + (-18164577231 : ℤ) * n^7 + (-10191147432 : ℤ) * n^8 + (-4137256830 : ℤ) * n^9 + (-1227591753 : ℤ) * n^10 + (-264195441 : ℤ) * n^11 + (-40176456 : ℤ) * n^12 + (-4091328 : ℤ) * n^13 + (-249984 : ℤ) * n^14 + (-6912 : ℤ) * n^15
def certP11 (n : ℤ) : ℤ := (45792000 : ℤ) + (234102240 : ℤ) * n + (447582312 : ℤ) * n^2 + (219172896 : ℤ) * n^3 + (-627089634 : ℤ) * n^4 + (-1472106252 : ℤ) * n^5 + (-1623551181 : ℤ) * n^6 + (-1141234353 : ℤ) * n^7 + (-553789626 : ℤ) * n^8 + (-190513344 : ℤ) * n^9 + (-46489155 : ℤ) * n^10 + (-7876107 : ℤ) * n^11 + (-880548 : ℤ) * n^12 + (-58320 : ℤ) * n^13 + (-1728 : ℤ) * n^14
def certP12 (n : ℤ) : ℤ := (-284995584000 : ℤ) + (-3346068787200 : ℤ) * n + (-17819333015040 : ℤ) * n^2 + (-57791391713280 : ℤ) * n^3 + (-128805650843776 : ℤ) * n^4 + (-210590488556416 : ℤ) * n^5 + (-262836274117696 : ℤ) * n^6 + (-256988811372480 : ℤ) * n^7 + (-200246327394240 : ℤ) * n^8 + (-125729234679104 : ℤ) * n^9 + (-64019196144832 : ℤ) * n^10 + (-26500915691072 : ℤ) * n^11 + (-8907589665728 : ℤ) * n^12 + (-2418807258944 : ℤ) * n^13 + (-525554020608 : ℤ) * n^14 + (-89971222016 : ℤ) * n^15 + (-11849937920 : ℤ) * n^16 + (-1156903936 : ℤ) * n^17 + (-78721024 : ℤ) * n^18 + (-3325952 : ℤ) * n^19 + (-65536 : ℤ) * n^20
def certP13 (n : ℤ) : ℤ := (-284995584000 : ℤ) * n + (-3346068787200 : ℤ) * n^2 + (-17819333015040 : ℤ) * n^3 + (-57791391713280 : ℤ) * n^4 + (-128805650843776 : ℤ) * n^5 + (-210590488556416 : ℤ) * n^6 + (-262836274117696 : ℤ) * n^7 + (-256988811372480 : ℤ) * n^8 + (-200246327394240 : ℤ) * n^9 + (-125729234679104 : ℤ) * n^10 + (-64019196144832 : ℤ) * n^11 + (-26500915691072 : ℤ) * n^12 + (-8907589665728 : ℤ) * n^13 + (-2418807258944 : ℤ) * n^14 + (-525554020608 : ℤ) * n^15 + (-89971222016 : ℤ) * n^16 + (-11849937920 : ℤ) * n^17 + (-1156903936 : ℤ) * n^18 + (-78721024 : ℤ) * n^19 + (-3325952 : ℤ) * n^20 + (-65536 : ℤ) * n^21
def certP14 (n : ℤ) : ℤ := (71248896000 : ℤ) + (907766092800 : ℤ) * n + (5291350450560 : ℤ) * n^2 + (18831432286080 : ℤ) * n^3 + (45955241234464 : ℤ) * n^4 + (81853489301888 : ℤ) * n^5 + (110593953241328 : ℤ) * n^6 + (116275879064160 : ℤ) * n^7 + (96784684596544 : ℤ) * n^8 + (64513414487568 : ℤ) * n^9 + (34674957019536 : ℤ) * n^10 + (15073223514080 : ℤ) * n^11 + (5295577245664 : ℤ) * n^12 + (1496702826928 : ℤ) * n^13 + (337203299136 : ℤ) * n^14 + (59654339968 : ℤ) * n^15 + (8094437376 : ℤ) * n^16 + (811881216 : ℤ) * n^17 + (56611840 : ℤ) * n^18 + (2445312 : ℤ) * n^19 + (49152 : ℤ) * n^20
def certP15 (n : ℤ) : ℤ := (-407804544000 : ℤ) + (-2650162050000 : ℤ) * n + (-6462787252680 : ℤ) * n^2 + (-3717734910408 : ℤ) * n^3 + (18889877813592 : ℤ) * n^4 + (62447347111300 : ℤ) * n^5 + (105682082925228 : ℤ) * n^6 + (121942104990444 : ℤ) * n^7 + (104440198567764 : ℤ) * n^8 + (69000570623116 : ℤ) * n^9 + (35871664078364 : ℤ) * n^10 + (14819906040444 : ℤ) * n^11 + (4880322252660 : ℤ) * n^12 + (1277610703968 : ℤ) * n^13 + (263658277280 : ℤ) * n^14 + (42244081600 : ℤ) * n^15 + (5127647552 : ℤ) * n^16 + (453472256 : ℤ) * n^17 + (27379712 : ℤ) * n^18 + (999424 : ℤ) * n^19 + (16384 : ℤ) * n^20
def certP16 (n : ℤ) : ℤ := (-58257792000 : ℤ) + (-248707566000 : ℤ) * n + (-151998669240 : ℤ) * n^2 + (1280847220136 : ℤ) * n^3 + (4354436206024 : ℤ) * n^4 + (7471950580636 : ℤ) * n^5 + (8501325676292 : ℤ) * n^6 + (7010445038756 : ℤ) * n^7 + (4372283096236 : ℤ) * n^8 + (2110216556548 : ℤ) * n^9 + (797458205924 : ℤ) * n^10 + (236868257172 : ℤ) * n^11 + (55125383724 : ℤ) * n^12 + (9945687408 : ℤ) * n^13 + (1363397168 : ℤ) * n^14 + (137215168 : ℤ) * n^15 + (9553664 : ℤ) * n^16 + (410624 : ℤ) * n^17 + (8192 : ℤ) * n^18
def certP17 (n : ℤ) : ℤ := (138821760000 : ℤ) + (898273088400 : ℤ) * n + (2270716478120 : ℤ) * n^2 + (1999389371624 : ℤ) * n^3 + (-3390114313848 : ℤ) * n^4 + (-13719614405940 : ℤ) * n^5 + (-23194143092220 : ℤ) * n^6 + (-25689030173340 : ℤ) * n^7 + (-20709476842356 : ℤ) * n^8 + (-12692678083260 : ℤ) * n^9 + (-6040292549308 : ℤ) * n^10 + (-2253093610156 : ℤ) * n^11 + (-659735822964 : ℤ) * n^12 + (-150834747456 : ℤ) * n^13 + (-26585108880 : ℤ) * n^14 + (-3532704768 : ℤ) * n^15 + (-341174016 : ℤ) * n^16 + (-22502400 : ℤ) * n^17 + (-901120 : ℤ) * n^18 + (-16384 : ℤ) * n^19
def certP18 (n : ℤ) : ℤ := (45311616000 : ℤ) + (241963506000 : ℤ) * n + (452444235720 : ℤ) * n^2 + (35121733992 : ℤ) * n^3 + (-1484264237464 : ℤ) * n^4 + (-3455141209924 : ℤ) * n^5 + (-4528803484572 : ℤ) * n^6 + (-4088380256124 : ℤ) * n^7 + (-2722474541060 : ℤ) * n^8 + (-1380061184556 : ℤ) * n^9 + (-540498067324 : ℤ) * n^10 + (-164309787788 : ℤ) * n^11 + (-38636167684 : ℤ) * n^12 + (-6945618880 : ℤ) * n^13 + (-933925264 : ℤ) * n^14 + (-90519296 : ℤ) * n^15 + (-5935616 : ℤ) * n^16 + (-233472 : ℤ) * n^17 + (-4096 : ℤ) * n^18
def certP19 (n : ℤ) : ℤ := (25673340000 : ℤ) + (151449042000 : ℤ) * n + (357062877700 : ℤ) * n^2 + (329948894190 : ℤ) * n^3 + (-274651086762 : ℤ) * n^4 + (-1261787526421 : ℤ) * n^5 + (-1948937244113 : ℤ) * n^6 + (-1902433722550 : ℤ) * n^7 + (-1324089997482 : ℤ) * n^8 + (-687907076939 : ℤ) * n^9 + (-272051365543 : ℤ) * n^10 + (-82342500872 : ℤ) * n^11 + (-18970345992 : ℤ) * n^12 + (-3271274240 : ℤ) * n^13 + (-408918128 : ℤ) * n^14 + (-34976064 : ℤ) * n^15 + (-1829120 : ℤ) * n^16 + (-44032 : ℤ) * n^17
def certP20 (n : ℤ) : ℤ := (2253991200 : ℤ) + (10946180304 : ℤ) * n + (18224646540 : ℤ) * n^2 + (-127139886 : ℤ) * n^3 + (-50613312350 : ℤ) * n^4 + (-98919170327 : ℤ) * n^5 + (-107636522439 : ℤ) * n^6 + (-78803284766 : ℤ) * n^7 + (-41388180862 : ℤ) * n^8 + (-16024815017 : ℤ) * n^9 + (-4616375569 : ℤ) * n^10 + (-985921396 : ℤ) * n^11 + (-153593688 : ℤ) * n^12 + (-16893360 : ℤ) * n^13 + (-1235776 : ℤ) * n^14 + (-53504 : ℤ) * n^15 + (-1024 : ℤ) * n^16
def certP21 (n : ℤ) : ℤ := (-4435279200 : ℤ) + (-27120501264 : ℤ) * n + (-67247730900 : ℤ) * n^2 + (-71027496246 : ℤ) * n^3 + (24427618602 : ℤ) * n^4 + (185293433557 : ℤ) * n^5 + (292392680473 : ℤ) * n^6 + (277223111250 : ℤ) * n^7 + (182503528910 : ℤ) * n^8 + (87706784283 : ℤ) * n^9 + (31355814415 : ℤ) * n^10 + (8354507060 : ℤ) * n^11 + (1638678388 : ℤ) * n^12 + (229830320 : ℤ) * n^13 + (21801408 : ℤ) * n^14 + (1251584 : ℤ) * n^15 + (32768 : ℤ) * n^16
def certP22 (n : ℤ) : ℤ := (-807592800 : ℤ) + (-4399250976 : ℤ) * n + (-9283182972 : ℤ) * n^2 + (-6540019566 : ℤ) * n^3 + (9712820002 : ℤ) * n^4 + (29653890117 : ℤ) * n^5 + (37421169333 : ℤ) * n^6 + (29892834286 : ℤ) * n^7 + (16677882158 : ℤ) * n^8 + (6736105035 : ℤ) * n^9 + (1989321531 : ℤ) * n^10 + (426288800 : ℤ) * n^11 + (64573564 : ℤ) * n^12 + (6552912 : ℤ) * n^13 + (399168 : ℤ) * n^14 + (11008 : ℤ) * n^15
def certP23 (n : ℤ) : ℤ := (-78100800 : ℤ) + (-399354936 : ℤ) * n + (-764020344 : ℤ) * n^2 + (-375641946 : ℤ) * n^3 + (1067549972 : ℤ) * n^4 + (2511846527 : ℤ) * n^5 + (2775000609 : ℤ) * n^6 + (1954691262 : ℤ) * n^7 + (951080632 : ℤ) * n^8 + (328315489 : ℤ) * n^9 + (80460891 : ℤ) * n^10 + (13703316 : ℤ) * n^11 + (1541648 : ℤ) * n^12 + (102848 : ℤ) * n^13 + (3072 : ℤ) * n^14
def certP24 (n : ℤ) : ℤ := (-11448000 : ℤ) + (-55663560 : ℤ) * n + (-97979688 : ℤ) * n^2 + (-30298302 : ℤ) * n^3 + (164346984 : ℤ) * n^4 + (326939817 : ℤ) * n^5 + (324152841 : ℤ) * n^6 + (204270378 : ℤ) * n^7 + (87379812 : ℤ) * n^8 + (25783383 : ℤ) * n^9 + (5176443 : ℤ) * n^10 + (674916 : ℤ) * n^11 + (51408 : ℤ) * n^12 + (1728 : ℤ) * n^13
def certP25 (n : ℤ) : ℤ := (-4579200 : ℤ) + (-22036464 : ℤ) * n + (-38147292 : ℤ) * n^2 + (-10473102 : ℤ) * n^3 + (65850894 : ℤ) * n^4 + (127455357 : ℤ) * n^5 + (124118511 : ℤ) * n^6 + (76887882 : ℤ) * n^7 + (32312598 : ℤ) * n^8 + (9357555 : ℤ) * n^9 + (1841649 : ℤ) * n^10 + (235116 : ℤ) * n^11 + (17520 : ℤ) * n^12 + (576 : ℤ) * n^13

set_option maxHeartbeats 2000000 in
lemma kk_from_S1_S2 (aZ BZ : ℕ → ℕ → ℤ)
    (hB_step : ∀ N K, BZ N K = BZ N (K + 1) + aZ N K)
    (hS1 : ∀ N K, 1 ≤ N → N + 1 ≤ 2 * K →
      BZ (N + 1) K + (N : ℤ)^2 * BZ (N - 1) K - (2 * (N : ℤ) + 1) * BZ N K - aZ N (K - 1) + aZ N K = 0)
    (hS2 : ∀ (N K : ℕ), N ≤ 2 * K →
      ((N : ℤ) + 1)^2 * (2 * BZ N K - aZ N K) - (2 * (N : ℤ) + 1) * BZ (N + 1) K + ((N : ℤ) + (K : ℤ)) * aZ (N + 1) K = 0)
    (n : ℕ) :
    -64*(1 + (n : ℤ))^2*(2 + (n : ℤ))^2*(3 + (n : ℤ))*(1 + 2*(n : ℤ))^2*(3 + 2*(n : ℤ))^2*(5 + 2*(n : ℤ))^2*(549760 + 3266000*(n : ℤ) + 7264534*(n : ℤ)^2 + 8663374*(n : ℤ)^3 + 6333869*(n : ℤ)^4 + 3012795*(n : ℤ)^5 + 952323*(n : ℤ)^6 + 198469*(n : ℤ)^7 + 26156*(n : ℤ)^8 + 1968*(n : ℤ)^9 + 64*(n : ℤ)^10)*(BZ (2 * n) n) + 16*(2 + (n : ℤ))^2*(3 + (n : ℤ))*(3 + 2*(n : ℤ))^2*(5 + 2*(n : ℤ))^2*(-5543040 - 487964*(n : ℤ) + 78563984*(n : ℤ)^2 + 229526554*(n : ℤ)^3 + 325846005*(n : ℤ)^4 + 284054698*(n : ℤ)^5 + 165789363*(n : ℤ)^6 + 67385886*(n : ℤ)^7 + 19359535*(n : ℤ)^8 + 3917758*(n : ℤ)^9 + 545913*(n : ℤ)^10 + 49788*(n : ℤ)^11 + 2672*(n : ℤ)^12 + 64*(n : ℤ)^13)*(BZ (2 * (n + 1)) (n + 1)) - 4*(3 + (n : ℤ))*(5 + 2*(n : ℤ))^2*(-250467360 - 946158512*(n : ℤ) - 562569136*(n : ℤ)^2 + 3271711596*(n : ℤ)^3 + 9313604242*(n : ℤ)^4 + 12741784568*(n : ℤ)^5 + 11118771121*(n : ℤ)^6 + 6753094929*(n : ℤ)^7 + 2966908118*(n : ℤ)^8 + 959068672*(n : ℤ)^9 + 228837227*(n : ℤ)^10 + 39928763*(n : ℤ)^11 + 4969164*(n : ℤ)^12 + 419248*(n : ℤ)^13 + 21568*(n : ℤ)^14 + 512*(n : ℤ)^15)*(BZ (2 * (n + 2)) (n + 2)) + 2*(-1300242000 - 6360099840*(n : ℤ) - 10812498240*(n : ℤ)^2 - 778719870*(n : ℤ)^3 + 27672902302*(n : ℤ)^4 + 55047935941*(n : ℤ)^5 + 60004107039*(n : ℤ)^6 + 43766004538*(n : ℤ)^7 + 22820793074*(n : ℤ)^8 + 8747566435*(n : ℤ)^9 + 2488583381*(n : ℤ)^10 + 523718876*(n : ℤ)^11 + 80260596*(n : ℤ)^12 + 8677944*(n : ℤ)^13 + 624800*(n : ℤ)^14 + 26752*(n : ℤ)^15 + 512*(n : ℤ)^16)*(BZ (2 * (n + 3)) (n + 3)) - 3*(4 + (n : ℤ))*(8 + 3*(n : ℤ))*(10 + 3*(n : ℤ))*(-15900 - 61278*(n : ℤ) - 68928*(n : ℤ)^2 + 48699*(n : ℤ)^3 + 204716*(n : ℤ)^4 + 233810*(n : ℤ)^5 + 143536*(n : ℤ)^6 + 52389*(n : ℤ)^7 + 11324*(n : ℤ)^8 + 1328*(n : ℤ)^9 + 64*(n : ℤ)^10)*(BZ (2 * (n + 4)) (n + 4)) = 0 := by
  let a_0_0 : ℤ := aZ (2 * n + 0) (n + 0)
  let a_0_1 : ℤ := aZ (2 * n + 0) (n + 1)
  let a_1_0 : ℤ := aZ (2 * n + 1) (n + 0)
  let a_1_1 : ℤ := aZ (2 * n + 1) (n + 1)
  let a_1_2 : ℤ := aZ (2 * n + 1) (n + 2)
  let a_2_1 : ℤ := aZ (2 * n + 2) (n + 1)
  let a_2_2 : ℤ := aZ (2 * n + 2) (n + 2)
  let a_2_3 : ℤ := aZ (2 * n + 2) (n + 3)
  let a_3_1 : ℤ := aZ (2 * n + 3) (n + 1)
  let a_3_2 : ℤ := aZ (2 * n + 3) (n + 2)
  let a_3_3 : ℤ := aZ (2 * n + 3) (n + 3)
  let a_4_2 : ℤ := aZ (2 * n + 4) (n + 2)
  let a_4_3 : ℤ := aZ (2 * n + 4) (n + 3)
  let a_4_4 : ℤ := aZ (2 * n + 4) (n + 4)
  let a_5_2 : ℤ := aZ (2 * n + 5) (n + 2)
  let a_5_3 : ℤ := aZ (2 * n + 5) (n + 3)
  let a_5_4 : ℤ := aZ (2 * n + 5) (n + 4)
  let a_6_3 : ℤ := aZ (2 * n + 6) (n + 3)
  let a_6_4 : ℤ := aZ (2 * n + 6) (n + 4)
  let a_7_3 : ℤ := aZ (2 * n + 7) (n + 3)
  let a_7_4 : ℤ := aZ (2 * n + 7) (n + 4)
  let f0 : ℤ := BZ (2 * n + 1) (n + 1)
  let f1 : ℤ := BZ (2 * n + 3) (n + 2)
  let f2 : ℤ := BZ (2 * n + 5) (n + 3)
  let f3 : ℤ := BZ (2 * n + 7) (n + 4)
  let b0 : ℤ := BZ (2 * n + 0) (n + 0)
  let b1 : ℤ := BZ (2 * n + 2) (n + 1)
  let b2 : ℤ := BZ (2 * n + 4) (n + 2)
  let b3 : ℤ := BZ (2 * n + 6) (n + 3)
  let b4 : ℤ := BZ (2 * n + 8) (n + 4)
  have heq0 : (b1) + (2 * (n : ℤ) + 1)^2 * (b0 - a_0_0) - (2 * (2 * (n : ℤ) + 1) + 1) * (f0) - a_1_0 + a_1_1 = 0 := by
    have h0 := hS1 (2 * n + 1) (n + 1) (by omega) (by omega)
    dsimp only [a_0_0, a_1_0, a_1_1, b0, b1, f0]
    have hnorm : (2 * n + 1) + 1 = 2 * n + 2 ∧ (2 * n + 1) - 1 = 2 * n + 0 ∧ (n + 1) - 1 = n + 0 := by omega
    rw [hnorm.1, hnorm.2.1, hnorm.2.2] at h0
    have hs_1_0 := hB_step (2 * n + 0) (n + 0)
    have hnr_1_0 : n + 0 + 1 = n + 1 := by omega
    rw [hnr_1_0] at hs_1_0
    simp only [hs_1_0] at h0 ⊢
    push_cast at h0 ⊢; linear_combination h0
  have heq1 : (b1 - a_2_1) + (2 * (n : ℤ) + 1)^2 * (b0 - a_0_0 - a_0_1) - (2 * (2 * (n : ℤ) + 1) + 1) * (f0 - a_1_1) - a_1_1 + a_1_2 = 0 := by
    have h0 := hS1 (2 * n + 1) (n + 2) (by omega) (by omega)
    dsimp only [a_0_0, a_0_1, a_1_1, a_1_2, a_2_1, b0, b1, f0]
    have hnorm : (2 * n + 1) + 1 = 2 * n + 2 ∧ (2 * n + 1) - 1 = 2 * n + 0 ∧ (n + 2) - 1 = n + 1 := by omega
    rw [hnorm.1, hnorm.2.1, hnorm.2.2] at h0
    have hs_0_1 := hB_step (2 * n + 2) (n + 1)
    have hnr_0_1 : n + 1 + 1 = n + 2 := by omega
    rw [hnr_0_1] at hs_0_1
    have hs_1_0 := hB_step (2 * n + 0) (n + 0)
    have hnr_1_0 : n + 0 + 1 = n + 1 := by omega
    rw [hnr_1_0] at hs_1_0
    have hs_1_1 := hB_step (2 * n + 0) (n + 1)
    have hnr_1_1 : n + 1 + 1 = n + 2 := by omega
    rw [hnr_1_1] at hs_1_1
    have hs_2_1 := hB_step (2 * n + 1) (n + 1)
    have hnr_2_1 : n + 1 + 1 = n + 2 := by omega
    rw [hnr_2_1] at hs_2_1
    simp only [hs_0_1, hs_1_0, hs_1_1, hs_2_1] at h0 ⊢
    push_cast at h0 ⊢; linear_combination h0
  have heq2 : (f1) + (2 * (n : ℤ) + 2)^2 * (f0 - a_1_1) - (2 * (2 * (n : ℤ) + 2) + 1) * (b1 - a_2_1) - a_2_1 + a_2_2 = 0 := by
    have h0 := hS1 (2 * n + 2) (n + 2) (by omega) (by omega)
    dsimp only [a_1_1, a_2_1, a_2_2, b1, f0, f1]
    have hnorm : (2 * n + 2) + 1 = 2 * n + 3 ∧ (2 * n + 2) - 1 = 2 * n + 1 ∧ (n + 2) - 1 = n + 1 := by omega
    rw [hnorm.1, hnorm.2.1, hnorm.2.2] at h0
    have hs_1_1 := hB_step (2 * n + 1) (n + 1)
    have hnr_1_1 : n + 1 + 1 = n + 2 := by omega
    rw [hnr_1_1] at hs_1_1
    have hs_2_1 := hB_step (2 * n + 2) (n + 1)
    have hnr_2_1 : n + 1 + 1 = n + 2 := by omega
    rw [hnr_2_1] at hs_2_1
    simp only [hs_1_1, hs_2_1] at h0 ⊢
    push_cast at h0 ⊢; linear_combination h0
  have heq3 : (f1 - a_3_2) + (2 * (n : ℤ) + 2)^2 * (f0 - a_1_1 - a_1_2) - (2 * (2 * (n : ℤ) + 2) + 1) * (b1 - a_2_1 - a_2_2) - a_2_2 + a_2_3 = 0 := by
    have h0 := hS1 (2 * n + 2) (n + 3) (by omega) (by omega)
    dsimp only [a_1_1, a_1_2, a_2_1, a_2_2, a_2_3, a_3_2, b1, f0, f1]
    have hnorm : (2 * n + 2) + 1 = 2 * n + 3 ∧ (2 * n + 2) - 1 = 2 * n + 1 ∧ (n + 3) - 1 = n + 2 := by omega
    rw [hnorm.1, hnorm.2.1, hnorm.2.2] at h0
    have hs_0_2 := hB_step (2 * n + 3) (n + 2)
    have hnr_0_2 : n + 2 + 1 = n + 3 := by omega
    rw [hnr_0_2] at hs_0_2
    have hs_1_1 := hB_step (2 * n + 1) (n + 1)
    have hnr_1_1 : n + 1 + 1 = n + 2 := by omega
    rw [hnr_1_1] at hs_1_1
    have hs_1_2 := hB_step (2 * n + 1) (n + 2)
    have hnr_1_2 : n + 2 + 1 = n + 3 := by omega
    rw [hnr_1_2] at hs_1_2
    have hs_2_1 := hB_step (2 * n + 2) (n + 1)
    have hnr_2_1 : n + 1 + 1 = n + 2 := by omega
    rw [hnr_2_1] at hs_2_1
    have hs_2_2 := hB_step (2 * n + 2) (n + 2)
    have hnr_2_2 : n + 2 + 1 = n + 3 := by omega
    rw [hnr_2_2] at hs_2_2
    simp only [hs_0_2, hs_1_1, hs_1_2, hs_2_1, hs_2_2] at h0 ⊢
    push_cast at h0 ⊢; linear_combination h0
  have heq4 : (b2) + (2 * (n : ℤ) + 3)^2 * (b1 - a_2_1) - (2 * (2 * (n : ℤ) + 3) + 1) * (f1) - a_3_1 + a_3_2 = 0 := by
    have h0 := hS1 (2 * n + 3) (n + 2) (by omega) (by omega)
    dsimp only [a_2_1, a_3_1, a_3_2, b1, b2, f1]
    have hnorm : (2 * n + 3) + 1 = 2 * n + 4 ∧ (2 * n + 3) - 1 = 2 * n + 2 ∧ (n + 2) - 1 = n + 1 := by omega
    rw [hnorm.1, hnorm.2.1, hnorm.2.2] at h0
    have hs_1_1 := hB_step (2 * n + 2) (n + 1)
    have hnr_1_1 : n + 1 + 1 = n + 2 := by omega
    rw [hnr_1_1] at hs_1_1
    simp only [hs_1_1] at h0 ⊢
    push_cast at h0 ⊢; linear_combination h0
  have heq5 : (b2 - a_4_2) + (2 * (n : ℤ) + 3)^2 * (b1 - a_2_1 - a_2_2) - (2 * (2 * (n : ℤ) + 3) + 1) * (f1 - a_3_2) - a_3_2 + a_3_3 = 0 := by
    have h0 := hS1 (2 * n + 3) (n + 3) (by omega) (by omega)
    dsimp only [a_2_1, a_2_2, a_3_2, a_3_3, a_4_2, b1, b2, f1]
    have hnorm : (2 * n + 3) + 1 = 2 * n + 4 ∧ (2 * n + 3) - 1 = 2 * n + 2 ∧ (n + 3) - 1 = n + 2 := by omega
    rw [hnorm.1, hnorm.2.1, hnorm.2.2] at h0
    have hs_0_2 := hB_step (2 * n + 4) (n + 2)
    have hnr_0_2 : n + 2 + 1 = n + 3 := by omega
    rw [hnr_0_2] at hs_0_2
    have hs_1_1 := hB_step (2 * n + 2) (n + 1)
    have hnr_1_1 : n + 1 + 1 = n + 2 := by omega
    rw [hnr_1_1] at hs_1_1
    have hs_1_2 := hB_step (2 * n + 2) (n + 2)
    have hnr_1_2 : n + 2 + 1 = n + 3 := by omega
    rw [hnr_1_2] at hs_1_2
    have hs_2_2 := hB_step (2 * n + 3) (n + 2)
    have hnr_2_2 : n + 2 + 1 = n + 3 := by omega
    rw [hnr_2_2] at hs_2_2
    simp only [hs_0_2, hs_1_1, hs_1_2, hs_2_2] at h0 ⊢
    push_cast at h0 ⊢; linear_combination h0
  have heq6 : (f2) + (2 * (n : ℤ) + 4)^2 * (f1 - a_3_2) - (2 * (2 * (n : ℤ) + 4) + 1) * (b2 - a_4_2) - a_4_2 + a_4_3 = 0 := by
    have h0 := hS1 (2 * n + 4) (n + 3) (by omega) (by omega)
    dsimp only [a_3_2, a_4_2, a_4_3, b2, f1, f2]
    have hnorm : (2 * n + 4) + 1 = 2 * n + 5 ∧ (2 * n + 4) - 1 = 2 * n + 3 ∧ (n + 3) - 1 = n + 2 := by omega
    rw [hnorm.1, hnorm.2.1, hnorm.2.2] at h0
    have hs_1_2 := hB_step (2 * n + 3) (n + 2)
    have hnr_1_2 : n + 2 + 1 = n + 3 := by omega
    rw [hnr_1_2] at hs_1_2
    have hs_2_2 := hB_step (2 * n + 4) (n + 2)
    have hnr_2_2 : n + 2 + 1 = n + 3 := by omega
    rw [hnr_2_2] at hs_2_2
    simp only [hs_1_2, hs_2_2] at h0 ⊢
    push_cast at h0 ⊢; linear_combination h0
  have heq7 : (f2 - a_5_3) + (2 * (n : ℤ) + 4)^2 * (f1 - a_3_2 - a_3_3) - (2 * (2 * (n : ℤ) + 4) + 1) * (b2 - a_4_2 - a_4_3) - a_4_3 + a_4_4 = 0 := by
    have h0 := hS1 (2 * n + 4) (n + 4) (by omega) (by omega)
    dsimp only [a_3_2, a_3_3, a_4_2, a_4_3, a_4_4, a_5_3, b2, f1, f2]
    have hnorm : (2 * n + 4) + 1 = 2 * n + 5 ∧ (2 * n + 4) - 1 = 2 * n + 3 ∧ (n + 4) - 1 = n + 3 := by omega
    rw [hnorm.1, hnorm.2.1, hnorm.2.2] at h0
    have hs_0_3 := hB_step (2 * n + 5) (n + 3)
    have hnr_0_3 : n + 3 + 1 = n + 4 := by omega
    rw [hnr_0_3] at hs_0_3
    have hs_1_2 := hB_step (2 * n + 3) (n + 2)
    have hnr_1_2 : n + 2 + 1 = n + 3 := by omega
    rw [hnr_1_2] at hs_1_2
    have hs_1_3 := hB_step (2 * n + 3) (n + 3)
    have hnr_1_3 : n + 3 + 1 = n + 4 := by omega
    rw [hnr_1_3] at hs_1_3
    have hs_2_2 := hB_step (2 * n + 4) (n + 2)
    have hnr_2_2 : n + 2 + 1 = n + 3 := by omega
    rw [hnr_2_2] at hs_2_2
    have hs_2_3 := hB_step (2 * n + 4) (n + 3)
    have hnr_2_3 : n + 3 + 1 = n + 4 := by omega
    rw [hnr_2_3] at hs_2_3
    simp only [hs_0_3, hs_1_2, hs_1_3, hs_2_2, hs_2_3] at h0 ⊢
    push_cast at h0 ⊢; linear_combination h0
  have heq8 : (b3) + (2 * (n : ℤ) + 5)^2 * (b2 - a_4_2) - (2 * (2 * (n : ℤ) + 5) + 1) * (f2) - a_5_2 + a_5_3 = 0 := by
    have h0 := hS1 (2 * n + 5) (n + 3) (by omega) (by omega)
    dsimp only [a_4_2, a_5_2, a_5_3, b2, b3, f2]
    have hnorm : (2 * n + 5) + 1 = 2 * n + 6 ∧ (2 * n + 5) - 1 = 2 * n + 4 ∧ (n + 3) - 1 = n + 2 := by omega
    rw [hnorm.1, hnorm.2.1, hnorm.2.2] at h0
    have hs_1_2 := hB_step (2 * n + 4) (n + 2)
    have hnr_1_2 : n + 2 + 1 = n + 3 := by omega
    rw [hnr_1_2] at hs_1_2
    simp only [hs_1_2] at h0 ⊢
    push_cast at h0 ⊢; linear_combination h0
  have heq9 : (b3 - a_6_3) + (2 * (n : ℤ) + 5)^2 * (b2 - a_4_2 - a_4_3) - (2 * (2 * (n : ℤ) + 5) + 1) * (f2 - a_5_3) - a_5_3 + a_5_4 = 0 := by
    have h0 := hS1 (2 * n + 5) (n + 4) (by omega) (by omega)
    dsimp only [a_4_2, a_4_3, a_5_3, a_5_4, a_6_3, b2, b3, f2]
    have hnorm : (2 * n + 5) + 1 = 2 * n + 6 ∧ (2 * n + 5) - 1 = 2 * n + 4 ∧ (n + 4) - 1 = n + 3 := by omega
    rw [hnorm.1, hnorm.2.1, hnorm.2.2] at h0
    have hs_0_3 := hB_step (2 * n + 6) (n + 3)
    have hnr_0_3 : n + 3 + 1 = n + 4 := by omega
    rw [hnr_0_3] at hs_0_3
    have hs_1_2 := hB_step (2 * n + 4) (n + 2)
    have hnr_1_2 : n + 2 + 1 = n + 3 := by omega
    rw [hnr_1_2] at hs_1_2
    have hs_1_3 := hB_step (2 * n + 4) (n + 3)
    have hnr_1_3 : n + 3 + 1 = n + 4 := by omega
    rw [hnr_1_3] at hs_1_3
    have hs_2_3 := hB_step (2 * n + 5) (n + 3)
    have hnr_2_3 : n + 3 + 1 = n + 4 := by omega
    rw [hnr_2_3] at hs_2_3
    simp only [hs_0_3, hs_1_2, hs_1_3, hs_2_3] at h0 ⊢
    push_cast at h0 ⊢; linear_combination h0
  have heq10 : (f3) + (2 * (n : ℤ) + 6)^2 * (f2 - a_5_3) - (2 * (2 * (n : ℤ) + 6) + 1) * (b3 - a_6_3) - a_6_3 + a_6_4 = 0 := by
    have h0 := hS1 (2 * n + 6) (n + 4) (by omega) (by omega)
    dsimp only [a_5_3, a_6_3, a_6_4, b3, f2, f3]
    have hnorm : (2 * n + 6) + 1 = 2 * n + 7 ∧ (2 * n + 6) - 1 = 2 * n + 5 ∧ (n + 4) - 1 = n + 3 := by omega
    rw [hnorm.1, hnorm.2.1, hnorm.2.2] at h0
    have hs_1_3 := hB_step (2 * n + 5) (n + 3)
    have hnr_1_3 : n + 3 + 1 = n + 4 := by omega
    rw [hnr_1_3] at hs_1_3
    have hs_2_3 := hB_step (2 * n + 6) (n + 3)
    have hnr_2_3 : n + 3 + 1 = n + 4 := by omega
    rw [hnr_2_3] at hs_2_3
    simp only [hs_1_3, hs_2_3] at h0 ⊢
    push_cast at h0 ⊢; linear_combination h0
  have heq11 : (b4) + (2 * (n : ℤ) + 7)^2 * (b3 - a_6_3) - (2 * (2 * (n : ℤ) + 7) + 1) * (f3) - a_7_3 + a_7_4 = 0 := by
    have h0 := hS1 (2 * n + 7) (n + 4) (by omega) (by omega)
    dsimp only [a_6_3, a_7_3, a_7_4, b3, b4, f3]
    have hnorm : (2 * n + 7) + 1 = 2 * n + 8 ∧ (2 * n + 7) - 1 = 2 * n + 6 ∧ (n + 4) - 1 = n + 3 := by omega
    rw [hnorm.1, hnorm.2.1, hnorm.2.2] at h0
    have hs_1_3 := hB_step (2 * n + 6) (n + 3)
    have hnr_1_3 : n + 3 + 1 = n + 4 := by omega
    rw [hnr_1_3] at hs_1_3
    simp only [hs_1_3] at h0 ⊢
    push_cast at h0 ⊢; linear_combination h0
  have heq12 : ((2 * (n : ℤ) + 0) + 1)^2 * (2 * (b0) - a_0_0) - (2 * (2 * (n : ℤ) + 0) + 1) * (f0 + a_1_0) + ((2 * (n : ℤ) + 0) + ((n : ℤ) + 0)) * a_1_0 = 0 := by
    have h0 := hS2 (2 * n + 0) (n + 0) (by omega)
    dsimp only [a_0_0, a_1_0, b0, f0]
    have hnorm : (2 * n + 0) + 1 = 2 * n + 1 := by omega
    rw [hnorm] at h0
    have hs_1_0 := hB_step (2 * n + 1) (n + 0)
    have hnr_1_0 : n + 0 + 1 = n + 1 := by omega
    rw [hnr_1_0] at hs_1_0
    simp only [hs_1_0] at h0 ⊢
    push_cast at h0 ⊢; linear_combination h0
  have heq13 : ((2 * (n : ℤ) + 0) + 1)^2 * (2 * (b0 - a_0_0) - a_0_1) - (2 * (2 * (n : ℤ) + 0) + 1) * (f0) + ((2 * (n : ℤ) + 0) + ((n : ℤ) + 1)) * a_1_1 = 0 := by
    have h0 := hS2 (2 * n + 0) (n + 1) (by omega)
    dsimp only [a_0_0, a_0_1, a_1_1, b0, f0]
    have hnorm : (2 * n + 0) + 1 = 2 * n + 1 := by omega
    rw [hnorm] at h0
    have hs_0_0 := hB_step (2 * n + 0) (n + 0)
    have hnr_0_0 : n + 0 + 1 = n + 1 := by omega
    rw [hnr_0_0] at hs_0_0
    simp only [hs_0_0] at h0 ⊢
    push_cast at h0 ⊢; linear_combination h0
  have heq14 : ((2 * (n : ℤ) + 1) + 1)^2 * (2 * (f0) - a_1_1) - (2 * (2 * (n : ℤ) + 1) + 1) * (b1) + ((2 * (n : ℤ) + 1) + ((n : ℤ) + 1)) * a_2_1 = 0 := by
    have h0 := hS2 (2 * n + 1) (n + 1) (by omega)
    dsimp only [a_1_1, a_2_1, b1, f0]
    have hnorm : (2 * n + 1) + 1 = 2 * n + 2 := by omega
    rw [hnorm] at h0
    push_cast at h0 ⊢; linear_combination h0
  have heq15 : ((2 * (n : ℤ) + 1) + 1)^2 * (2 * (f0 - a_1_1) - a_1_2) - (2 * (2 * (n : ℤ) + 1) + 1) * (b1 - a_2_1) + ((2 * (n : ℤ) + 1) + ((n : ℤ) + 2)) * a_2_2 = 0 := by
    have h0 := hS2 (2 * n + 1) (n + 2) (by omega)
    dsimp only [a_1_1, a_1_2, a_2_1, a_2_2, b1, f0]
    have hnorm : (2 * n + 1) + 1 = 2 * n + 2 := by omega
    rw [hnorm] at h0
    have hs_0_1 := hB_step (2 * n + 1) (n + 1)
    have hnr_0_1 : n + 1 + 1 = n + 2 := by omega
    rw [hnr_0_1] at hs_0_1
    have hs_1_1 := hB_step (2 * n + 2) (n + 1)
    have hnr_1_1 : n + 1 + 1 = n + 2 := by omega
    rw [hnr_1_1] at hs_1_1
    simp only [hs_0_1, hs_1_1] at h0 ⊢
    push_cast at h0 ⊢; linear_combination h0
  have heq16 : ((2 * (n : ℤ) + 2) + 1)^2 * (2 * (b1) - a_2_1) - (2 * (2 * (n : ℤ) + 2) + 1) * (f1 + a_3_1) + ((2 * (n : ℤ) + 2) + ((n : ℤ) + 1)) * a_3_1 = 0 := by
    have h0 := hS2 (2 * n + 2) (n + 1) (by omega)
    dsimp only [a_2_1, a_3_1, b1, f1]
    have hnorm : (2 * n + 2) + 1 = 2 * n + 3 := by omega
    rw [hnorm] at h0
    have hs_1_1 := hB_step (2 * n + 3) (n + 1)
    have hnr_1_1 : n + 1 + 1 = n + 2 := by omega
    rw [hnr_1_1] at hs_1_1
    simp only [hs_1_1] at h0 ⊢
    push_cast at h0 ⊢; linear_combination h0
  have heq17 : ((2 * (n : ℤ) + 2) + 1)^2 * (2 * (b1 - a_2_1) - a_2_2) - (2 * (2 * (n : ℤ) + 2) + 1) * (f1) + ((2 * (n : ℤ) + 2) + ((n : ℤ) + 2)) * a_3_2 = 0 := by
    have h0 := hS2 (2 * n + 2) (n + 2) (by omega)
    dsimp only [a_2_1, a_2_2, a_3_2, b1, f1]
    have hnorm : (2 * n + 2) + 1 = 2 * n + 3 := by omega
    rw [hnorm] at h0
    have hs_0_1 := hB_step (2 * n + 2) (n + 1)
    have hnr_0_1 : n + 1 + 1 = n + 2 := by omega
    rw [hnr_0_1] at hs_0_1
    simp only [hs_0_1] at h0 ⊢
    push_cast at h0 ⊢; linear_combination h0
  have heq18 : ((2 * (n : ℤ) + 2) + 1)^2 * (2 * (b1 - a_2_1 - a_2_2) - a_2_3) - (2 * (2 * (n : ℤ) + 2) + 1) * (f1 - a_3_2) + ((2 * (n : ℤ) + 2) + ((n : ℤ) + 3)) * a_3_3 = 0 := by
    have h0 := hS2 (2 * n + 2) (n + 3) (by omega)
    dsimp only [a_2_1, a_2_2, a_2_3, a_3_2, a_3_3, b1, f1]
    have hnorm : (2 * n + 2) + 1 = 2 * n + 3 := by omega
    rw [hnorm] at h0
    have hs_0_1 := hB_step (2 * n + 2) (n + 1)
    have hnr_0_1 : n + 1 + 1 = n + 2 := by omega
    rw [hnr_0_1] at hs_0_1
    have hs_0_2 := hB_step (2 * n + 2) (n + 2)
    have hnr_0_2 : n + 2 + 1 = n + 3 := by omega
    rw [hnr_0_2] at hs_0_2
    have hs_1_2 := hB_step (2 * n + 3) (n + 2)
    have hnr_1_2 : n + 2 + 1 = n + 3 := by omega
    rw [hnr_1_2] at hs_1_2
    simp only [hs_0_1, hs_0_2, hs_1_2] at h0 ⊢
    push_cast at h0 ⊢; linear_combination h0
  have heq19 : ((2 * (n : ℤ) + 3) + 1)^2 * (2 * (f1 - a_3_2) - a_3_3) - (2 * (2 * (n : ℤ) + 3) + 1) * (b2 - a_4_2) + ((2 * (n : ℤ) + 3) + ((n : ℤ) + 3)) * a_4_3 = 0 := by
    have h0 := hS2 (2 * n + 3) (n + 3) (by omega)
    dsimp only [a_3_2, a_3_3, a_4_2, a_4_3, b2, f1]
    have hnorm : (2 * n + 3) + 1 = 2 * n + 4 := by omega
    rw [hnorm] at h0
    have hs_0_2 := hB_step (2 * n + 3) (n + 2)
    have hnr_0_2 : n + 2 + 1 = n + 3 := by omega
    rw [hnr_0_2] at hs_0_2
    have hs_1_2 := hB_step (2 * n + 4) (n + 2)
    have hnr_1_2 : n + 2 + 1 = n + 3 := by omega
    rw [hnr_1_2] at hs_1_2
    simp only [hs_0_2, hs_1_2] at h0 ⊢
    push_cast at h0 ⊢; linear_combination h0
  have heq20 : ((2 * (n : ℤ) + 4) + 1)^2 * (2 * (b2) - a_4_2) - (2 * (2 * (n : ℤ) + 4) + 1) * (f2 + a_5_2) + ((2 * (n : ℤ) + 4) + ((n : ℤ) + 2)) * a_5_2 = 0 := by
    have h0 := hS2 (2 * n + 4) (n + 2) (by omega)
    dsimp only [a_4_2, a_5_2, b2, f2]
    have hnorm : (2 * n + 4) + 1 = 2 * n + 5 := by omega
    rw [hnorm] at h0
    have hs_1_2 := hB_step (2 * n + 5) (n + 2)
    have hnr_1_2 : n + 2 + 1 = n + 3 := by omega
    rw [hnr_1_2] at hs_1_2
    simp only [hs_1_2] at h0 ⊢
    push_cast at h0 ⊢; linear_combination h0
  have heq21 : ((2 * (n : ℤ) + 4) + 1)^2 * (2 * (b2 - a_4_2) - a_4_3) - (2 * (2 * (n : ℤ) + 4) + 1) * (f2) + ((2 * (n : ℤ) + 4) + ((n : ℤ) + 3)) * a_5_3 = 0 := by
    have h0 := hS2 (2 * n + 4) (n + 3) (by omega)
    dsimp only [a_4_2, a_4_3, a_5_3, b2, f2]
    have hnorm : (2 * n + 4) + 1 = 2 * n + 5 := by omega
    rw [hnorm] at h0
    have hs_0_2 := hB_step (2 * n + 4) (n + 2)
    have hnr_0_2 : n + 2 + 1 = n + 3 := by omega
    rw [hnr_0_2] at hs_0_2
    simp only [hs_0_2] at h0 ⊢
    push_cast at h0 ⊢; linear_combination h0
  have heq22 : ((2 * (n : ℤ) + 4) + 1)^2 * (2 * (b2 - a_4_2 - a_4_3) - a_4_4) - (2 * (2 * (n : ℤ) + 4) + 1) * (f2 - a_5_3) + ((2 * (n : ℤ) + 4) + ((n : ℤ) + 4)) * a_5_4 = 0 := by
    have h0 := hS2 (2 * n + 4) (n + 4) (by omega)
    dsimp only [a_4_2, a_4_3, a_4_4, a_5_3, a_5_4, b2, f2]
    have hnorm : (2 * n + 4) + 1 = 2 * n + 5 := by omega
    rw [hnorm] at h0
    have hs_0_2 := hB_step (2 * n + 4) (n + 2)
    have hnr_0_2 : n + 2 + 1 = n + 3 := by omega
    rw [hnr_0_2] at hs_0_2
    have hs_0_3 := hB_step (2 * n + 4) (n + 3)
    have hnr_0_3 : n + 3 + 1 = n + 4 := by omega
    rw [hnr_0_3] at hs_0_3
    have hs_1_3 := hB_step (2 * n + 5) (n + 3)
    have hnr_1_3 : n + 3 + 1 = n + 4 := by omega
    rw [hnr_1_3] at hs_1_3
    simp only [hs_0_2, hs_0_3, hs_1_3] at h0 ⊢
    push_cast at h0 ⊢; linear_combination h0
  have heq23 : ((2 * (n : ℤ) + 5) + 1)^2 * (2 * (f2 - a_5_3) - a_5_4) - (2 * (2 * (n : ℤ) + 5) + 1) * (b3 - a_6_3) + ((2 * (n : ℤ) + 5) + ((n : ℤ) + 4)) * a_6_4 = 0 := by
    have h0 := hS2 (2 * n + 5) (n + 4) (by omega)
    dsimp only [a_5_3, a_5_4, a_6_3, a_6_4, b3, f2]
    have hnorm : (2 * n + 5) + 1 = 2 * n + 6 := by omega
    rw [hnorm] at h0
    have hs_0_3 := hB_step (2 * n + 5) (n + 3)
    have hnr_0_3 : n + 3 + 1 = n + 4 := by omega
    rw [hnr_0_3] at hs_0_3
    have hs_1_3 := hB_step (2 * n + 6) (n + 3)
    have hnr_1_3 : n + 3 + 1 = n + 4 := by omega
    rw [hnr_1_3] at hs_1_3
    simp only [hs_0_3, hs_1_3] at h0 ⊢
    push_cast at h0 ⊢; linear_combination h0
  have heq24 : ((2 * (n : ℤ) + 6) + 1)^2 * (2 * (b3) - a_6_3) - (2 * (2 * (n : ℤ) + 6) + 1) * (f3 + a_7_3) + ((2 * (n : ℤ) + 6) + ((n : ℤ) + 3)) * a_7_3 = 0 := by
    have h0 := hS2 (2 * n + 6) (n + 3) (by omega)
    dsimp only [a_6_3, a_7_3, b3, f3]
    have hnorm : (2 * n + 6) + 1 = 2 * n + 7 := by omega
    rw [hnorm] at h0
    have hs_1_3 := hB_step (2 * n + 7) (n + 3)
    have hnr_1_3 : n + 3 + 1 = n + 4 := by omega
    rw [hnr_1_3] at hs_1_3
    simp only [hs_1_3] at h0 ⊢
    push_cast at h0 ⊢; linear_combination h0
  have heq25 : ((2 * (n : ℤ) + 6) + 1)^2 * (2 * (b3 - a_6_3) - a_6_4) - (2 * (2 * (n : ℤ) + 6) + 1) * (f3) + ((2 * (n : ℤ) + 6) + ((n : ℤ) + 4)) * a_7_4 = 0 := by
    have h0 := hS2 (2 * n + 6) (n + 4) (by omega)
    dsimp only [a_6_3, a_6_4, a_7_4, b3, f3]
    have hnorm : (2 * n + 6) + 1 = 2 * n + 7 := by omega
    rw [hnorm] at h0
    have hs_0_3 := hB_step (2 * n + 6) (n + 3)
    have hnr_0_3 : n + 3 + 1 = n + 4 := by omega
    rw [hnr_0_3] at hs_0_3
    simp only [hs_0_3] at h0 ⊢
    push_cast at h0 ⊢; linear_combination h0
  have hcomb : certP0 (n : ℤ) * ((b1) + (2 * (n : ℤ) + 1)^2 * (b0 - a_0_0) - (2 * (2 * (n : ℤ) + 1) + 1) * (f0) - a_1_0 + a_1_1) + certP1 (n : ℤ) * ((b1 - a_2_1) + (2 * (n : ℤ) + 1)^2 * (b0 - a_0_0 - a_0_1) - (2 * (2 * (n : ℤ) + 1) + 1) * (f0 - a_1_1) - a_1_1 + a_1_2) + certP2 (n : ℤ) * ((f1) + (2 * (n : ℤ) + 2)^2 * (f0 - a_1_1) - (2 * (2 * (n : ℤ) + 2) + 1) * (b1 - a_2_1) - a_2_1 + a_2_2) + certP3 (n : ℤ) * ((f1 - a_3_2) + (2 * (n : ℤ) + 2)^2 * (f0 - a_1_1 - a_1_2) - (2 * (2 * (n : ℤ) + 2) + 1) * (b1 - a_2_1 - a_2_2) - a_2_2 + a_2_3) + certP4 (n : ℤ) * ((b2) + (2 * (n : ℤ) + 3)^2 * (b1 - a_2_1) - (2 * (2 * (n : ℤ) + 3) + 1) * (f1) - a_3_1 + a_3_2) + certP5 (n : ℤ) * ((b2 - a_4_2) + (2 * (n : ℤ) + 3)^2 * (b1 - a_2_1 - a_2_2) - (2 * (2 * (n : ℤ) + 3) + 1) * (f1 - a_3_2) - a_3_2 + a_3_3) + certP6 (n : ℤ) * ((f2) + (2 * (n : ℤ) + 4)^2 * (f1 - a_3_2) - (2 * (2 * (n : ℤ) + 4) + 1) * (b2 - a_4_2) - a_4_2 + a_4_3) + certP7 (n : ℤ) * ((f2 - a_5_3) + (2 * (n : ℤ) + 4)^2 * (f1 - a_3_2 - a_3_3) - (2 * (2 * (n : ℤ) + 4) + 1) * (b2 - a_4_2 - a_4_3) - a_4_3 + a_4_4) + certP8 (n : ℤ) * ((b3) + (2 * (n : ℤ) + 5)^2 * (b2 - a_4_2) - (2 * (2 * (n : ℤ) + 5) + 1) * (f2) - a_5_2 + a_5_3) + certP9 (n : ℤ) * ((b3 - a_6_3) + (2 * (n : ℤ) + 5)^2 * (b2 - a_4_2 - a_4_3) - (2 * (2 * (n : ℤ) + 5) + 1) * (f2 - a_5_3) - a_5_3 + a_5_4) + certP10 (n : ℤ) * ((f3) + (2 * (n : ℤ) + 6)^2 * (f2 - a_5_3) - (2 * (2 * (n : ℤ) + 6) + 1) * (b3 - a_6_3) - a_6_3 + a_6_4) + certP11 (n : ℤ) * ((b4) + (2 * (n : ℤ) + 7)^2 * (b3 - a_6_3) - (2 * (2 * (n : ℤ) + 7) + 1) * (f3) - a_7_3 + a_7_4) + certP12 (n : ℤ) * (((2 * (n : ℤ) + 0) + 1)^2 * (2 * (b0) - a_0_0) - (2 * (2 * (n : ℤ) + 0) + 1) * (f0 + a_1_0) + ((2 * (n : ℤ) + 0) + ((n : ℤ) + 0)) * a_1_0) + certP13 (n : ℤ) * (((2 * (n : ℤ) + 0) + 1)^2 * (2 * (b0 - a_0_0) - a_0_1) - (2 * (2 * (n : ℤ) + 0) + 1) * (f0) + ((2 * (n : ℤ) + 0) + ((n : ℤ) + 1)) * a_1_1) + certP14 (n : ℤ) * (((2 * (n : ℤ) + 1) + 1)^2 * (2 * (f0) - a_1_1) - (2 * (2 * (n : ℤ) + 1) + 1) * (b1) + ((2 * (n : ℤ) + 1) + ((n : ℤ) + 1)) * a_2_1) + certP15 (n : ℤ) * (((2 * (n : ℤ) + 1) + 1)^2 * (2 * (f0 - a_1_1) - a_1_2) - (2 * (2 * (n : ℤ) + 1) + 1) * (b1 - a_2_1) + ((2 * (n : ℤ) + 1) + ((n : ℤ) + 2)) * a_2_2) + certP16 (n : ℤ) * (((2 * (n : ℤ) + 2) + 1)^2 * (2 * (b1) - a_2_1) - (2 * (2 * (n : ℤ) + 2) + 1) * (f1 + a_3_1) + ((2 * (n : ℤ) + 2) + ((n : ℤ) + 1)) * a_3_1) + certP17 (n : ℤ) * (((2 * (n : ℤ) + 2) + 1)^2 * (2 * (b1 - a_2_1) - a_2_2) - (2 * (2 * (n : ℤ) + 2) + 1) * (f1) + ((2 * (n : ℤ) + 2) + ((n : ℤ) + 2)) * a_3_2) + certP18 (n : ℤ) * (((2 * (n : ℤ) + 2) + 1)^2 * (2 * (b1 - a_2_1 - a_2_2) - a_2_3) - (2 * (2 * (n : ℤ) + 2) + 1) * (f1 - a_3_2) + ((2 * (n : ℤ) + 2) + ((n : ℤ) + 3)) * a_3_3) + certP19 (n : ℤ) * (((2 * (n : ℤ) + 3) + 1)^2 * (2 * (f1 - a_3_2) - a_3_3) - (2 * (2 * (n : ℤ) + 3) + 1) * (b2 - a_4_2) + ((2 * (n : ℤ) + 3) + ((n : ℤ) + 3)) * a_4_3) + certP20 (n : ℤ) * (((2 * (n : ℤ) + 4) + 1)^2 * (2 * (b2) - a_4_2) - (2 * (2 * (n : ℤ) + 4) + 1) * (f2 + a_5_2) + ((2 * (n : ℤ) + 4) + ((n : ℤ) + 2)) * a_5_2) + certP21 (n : ℤ) * (((2 * (n : ℤ) + 4) + 1)^2 * (2 * (b2 - a_4_2) - a_4_3) - (2 * (2 * (n : ℤ) + 4) + 1) * (f2) + ((2 * (n : ℤ) + 4) + ((n : ℤ) + 3)) * a_5_3) + certP22 (n : ℤ) * (((2 * (n : ℤ) + 4) + 1)^2 * (2 * (b2 - a_4_2 - a_4_3) - a_4_4) - (2 * (2 * (n : ℤ) + 4) + 1) * (f2 - a_5_3) + ((2 * (n : ℤ) + 4) + ((n : ℤ) + 4)) * a_5_4) + certP23 (n : ℤ) * (((2 * (n : ℤ) + 5) + 1)^2 * (2 * (f2 - a_5_3) - a_5_4) - (2 * (2 * (n : ℤ) + 5) + 1) * (b3 - a_6_3) + ((2 * (n : ℤ) + 5) + ((n : ℤ) + 4)) * a_6_4) + certP24 (n : ℤ) * (((2 * (n : ℤ) + 6) + 1)^2 * (2 * (b3) - a_6_3) - (2 * (2 * (n : ℤ) + 6) + 1) * (f3 + a_7_3) + ((2 * (n : ℤ) + 6) + ((n : ℤ) + 3)) * a_7_3) + certP25 (n : ℤ) * (((2 * (n : ℤ) + 6) + 1)^2 * (2 * (b3 - a_6_3) - a_6_4) - (2 * (2 * (n : ℤ) + 6) + 1) * (f3) + ((2 * (n : ℤ) + 6) + ((n : ℤ) + 4)) * a_7_4) = 0 := by
    rw [heq0, heq1, heq2, heq3, heq4, heq5, heq6, heq7, heq8, heq9, heq10, heq11, heq12, heq13, heq14, heq15, heq16, heq17, heq18, heq19, heq20, heq21, heq22, heq23, heq24, heq25]; ring
  let z : ℤ := (n : ℤ)
  have hc_a_0_0 : certP0 z * (-((2 * z + 1)^2)) + certP1 z * (-((2 * z + 1)^2)) + certP12 z * (-((2 * z + 0) + 1)^2) + certP13 z * (-(2 * ((2 * z + 0) + 1)^2)) = 0 := by unfold certP0 certP1 certP12 certP13; ring
  have hc_a_0_1 : certP1 z * (-((2 * z + 1)^2)) + certP13 z * (-((2 * z + 0) + 1)^2) = 0 := by unfold certP1 certP13; ring
  have hc_a_1_0 : certP0 z * (-1) + certP12 z * (-(2 * (2 * z + 0) + 1) + ((2 * z + 0) + (z + 0))) = 0 := by unfold certP0 certP12; ring
  have hc_a_1_1 : certP0 z * (1) + certP1 z * (-(-(2 * (2 * z + 1) + 1)) + -1) + certP2 z * (-((2 * z + 2)^2)) + certP3 z * (-((2 * z + 2)^2)) + certP13 z * (((2 * z + 0) + (z + 1))) + certP14 z * (-((2 * z + 1) + 1)^2) + certP15 z * (-(2 * ((2 * z + 1) + 1)^2)) = 0 := by unfold certP0 certP1 certP2 certP3 certP13 certP14 certP15; ring
  have hc_a_1_2 : certP1 z * (1) + certP3 z * (-((2 * z + 2)^2)) + certP15 z * (-((2 * z + 1) + 1)^2) = 0 := by unfold certP1 certP3 certP15; ring
  have hc_a_2_1 : certP1 z * (-(1)) + certP2 z * (-(-(2 * (2 * z + 2) + 1)) + -1) + certP3 z * (-(-(2 * (2 * z + 2) + 1))) + certP4 z * (-((2 * z + 3)^2)) + certP5 z * (-((2 * z + 3)^2)) + certP14 z * (((2 * z + 1) + (z + 1))) + certP15 z * (-(-(2 * (2 * z + 1) + 1))) + certP16 z * (-((2 * z + 2) + 1)^2) + certP17 z * (-(2 * ((2 * z + 2) + 1)^2)) + certP18 z * (-(2 * ((2 * z + 2) + 1)^2)) = 0 := by unfold certP1 certP2 certP3 certP4 certP5 certP14 certP15 certP16 certP17 certP18; ring
  have hc_a_2_2 : certP2 z * (1) + certP3 z * (-(-(2 * (2 * z + 2) + 1)) + -1) + certP5 z * (-((2 * z + 3)^2)) + certP15 z * (((2 * z + 1) + (z + 2))) + certP17 z * (-((2 * z + 2) + 1)^2) + certP18 z * (-(2 * ((2 * z + 2) + 1)^2)) = 0 := by unfold certP2 certP3 certP5 certP15 certP17 certP18; ring
  have hc_a_2_3 : certP3 z * (1) + certP18 z * (-((2 * z + 2) + 1)^2) = 0 := by unfold certP3 certP18; ring
  have hc_a_3_1 : certP4 z * (-1) + certP16 z * (-(2 * (2 * z + 2) + 1) + ((2 * z + 2) + (z + 1))) = 0 := by unfold certP4 certP16; ring
  have hc_a_3_2 : certP3 z * (-(1)) + certP4 z * (1) + certP5 z * (-(-(2 * (2 * z + 3) + 1)) + -1) + certP6 z * (-((2 * z + 4)^2)) + certP7 z * (-((2 * z + 4)^2)) + certP17 z * (((2 * z + 2) + (z + 2))) + certP18 z * (-(-(2 * (2 * z + 2) + 1))) + certP19 z * (-(2 * ((2 * z + 3) + 1)^2)) = 0 := by unfold certP3 certP4 certP5 certP6 certP7 certP17 certP18 certP19; ring
  have hc_a_3_3 : certP5 z * (1) + certP7 z * (-((2 * z + 4)^2)) + certP18 z * (((2 * z + 2) + (z + 3))) + certP19 z * (-((2 * z + 3) + 1)^2) = 0 := by unfold certP5 certP7 certP18 certP19; ring
  have hc_a_4_2 : certP5 z * (-(1)) + certP6 z * (-(-(2 * (2 * z + 4) + 1)) + -1) + certP7 z * (-(-(2 * (2 * z + 4) + 1))) + certP8 z * (-((2 * z + 5)^2)) + certP9 z * (-((2 * z + 5)^2)) + certP19 z * (-(-(2 * (2 * z + 3) + 1))) + certP20 z * (-((2 * z + 4) + 1)^2) + certP21 z * (-(2 * ((2 * z + 4) + 1)^2)) + certP22 z * (-(2 * ((2 * z + 4) + 1)^2)) = 0 := by unfold certP5 certP6 certP7 certP8 certP9 certP19 certP20 certP21 certP22; ring
  have hc_a_4_3 : certP6 z * (1) + certP7 z * (-(-(2 * (2 * z + 4) + 1)) + -1) + certP9 z * (-((2 * z + 5)^2)) + certP19 z * (((2 * z + 3) + (z + 3))) + certP21 z * (-((2 * z + 4) + 1)^2) + certP22 z * (-(2 * ((2 * z + 4) + 1)^2)) = 0 := by unfold certP6 certP7 certP9 certP19 certP21 certP22; ring
  have hc_a_4_4 : certP7 z * (1) + certP22 z * (-((2 * z + 4) + 1)^2) = 0 := by unfold certP7 certP22; ring
  have hc_a_5_2 : certP8 z * (-1) + certP20 z * (-(2 * (2 * z + 4) + 1) + ((2 * z + 4) + (z + 2))) = 0 := by unfold certP8 certP20; ring
  have hc_a_5_3 : certP7 z * (-(1)) + certP8 z * (1) + certP9 z * (-(-(2 * (2 * z + 5) + 1)) + -1) + certP10 z * (-((2 * z + 6)^2)) + certP21 z * (((2 * z + 4) + (z + 3))) + certP22 z * (-(-(2 * (2 * z + 4) + 1))) + certP23 z * (-(2 * ((2 * z + 5) + 1)^2)) = 0 := by unfold certP7 certP8 certP9 certP10 certP21 certP22 certP23; ring
  have hc_a_5_4 : certP9 z * (1) + certP22 z * (((2 * z + 4) + (z + 4))) + certP23 z * (-((2 * z + 5) + 1)^2) = 0 := by unfold certP9 certP22 certP23; ring
  have hc_a_6_3 : certP9 z * (-(1)) + certP10 z * (-(-(2 * (2 * z + 6) + 1)) + -1) + certP11 z * (-((2 * z + 7)^2)) + certP23 z * (-(-(2 * (2 * z + 5) + 1))) + certP24 z * (-((2 * z + 6) + 1)^2) + certP25 z * (-(2 * ((2 * z + 6) + 1)^2)) = 0 := by unfold certP9 certP10 certP11 certP23 certP24 certP25; ring
  have hc_a_6_4 : certP10 z * (1) + certP23 z * (((2 * z + 5) + (z + 4))) + certP25 z * (-((2 * z + 6) + 1)^2) = 0 := by unfold certP10 certP23 certP25; ring
  have hc_a_7_3 : certP11 z * (-1) + certP24 z * (-(2 * (2 * z + 6) + 1) + ((2 * z + 6) + (z + 3))) = 0 := by unfold certP11 certP24; ring
  have hc_a_7_4 : certP11 z * (1) + certP25 z * (((2 * z + 6) + (z + 4))) = 0 := by unfold certP11 certP25; ring
  have hc_f0 : certP0 z * (-(2 * (2 * z + 1) + 1)) + certP1 z * (-(2 * (2 * z + 1) + 1)) + certP2 z * ((2 * z + 2)^2) + certP3 z * ((2 * z + 2)^2) + certP12 z * (-(2 * (2 * z + 0) + 1)) + certP13 z * (-(2 * (2 * z + 0) + 1)) + certP14 z * (2 * ((2 * z + 1) + 1)^2) + certP15 z * (2 * ((2 * z + 1) + 1)^2) = 0 := by unfold certP0 certP1 certP2 certP3 certP12 certP13 certP14 certP15; ring
  have hc_f1 : certP2 z * (1) + certP3 z * (1) + certP4 z * (-(2 * (2 * z + 3) + 1)) + certP5 z * (-(2 * (2 * z + 3) + 1)) + certP6 z * ((2 * z + 4)^2) + certP7 z * ((2 * z + 4)^2) + certP16 z * (-(2 * (2 * z + 2) + 1)) + certP17 z * (-(2 * (2 * z + 2) + 1)) + certP18 z * (-(2 * (2 * z + 2) + 1)) + certP19 z * (2 * ((2 * z + 3) + 1)^2) = 0 := by unfold certP2 certP3 certP4 certP5 certP6 certP7 certP16 certP17 certP18 certP19; ring
  have hc_f2 : certP6 z * (1) + certP7 z * (1) + certP8 z * (-(2 * (2 * z + 5) + 1)) + certP9 z * (-(2 * (2 * z + 5) + 1)) + certP10 z * ((2 * z + 6)^2) + certP20 z * (-(2 * (2 * z + 4) + 1)) + certP21 z * (-(2 * (2 * z + 4) + 1)) + certP22 z * (-(2 * (2 * z + 4) + 1)) + certP23 z * (2 * ((2 * z + 5) + 1)^2) = 0 := by unfold certP6 certP7 certP8 certP9 certP10 certP20 certP21 certP22 certP23; ring
  have hc_f3 : certP10 z * (1) + certP11 z * (-(2 * (2 * z + 7) + 1)) + certP24 z * (-(2 * (2 * z + 6) + 1)) + certP25 z * (-(2 * (2 * z + 6) + 1)) = 0 := by unfold certP10 certP11 certP24 certP25; ring
  have hc_b0 : certP0 z * ((2 * z + 1)^2) + certP1 z * ((2 * z + 1)^2) + certP12 z * (2 * ((2 * z + 0) + 1)^2) + certP13 z * (2 * ((2 * z + 0) + 1)^2) = (z + 3) * (-64*(1 + z)^2*(2 + z)^2*(3 + z)*(1 + 2*z)^2*(3 + 2*z)^2*(5 + 2*z)^2*(549760 + 3266000*z + 7264534*z^2 + 8663374*z^3 + 6333869*z^4 + 3012795*z^5 + 952323*z^6 + 198469*z^7 + 26156*z^8 + 1968*z^9 + 64*z^10)) := by unfold certP0 certP1 certP12 certP13; ring
  have hc_b1 : certP0 z * (1) + certP1 z * (1) + certP2 z * (-(2 * (2 * z + 2) + 1)) + certP3 z * (-(2 * (2 * z + 2) + 1)) + certP4 z * ((2 * z + 3)^2) + certP5 z * ((2 * z + 3)^2) + certP14 z * (-(2 * (2 * z + 1) + 1)) + certP15 z * (-(2 * (2 * z + 1) + 1)) + certP16 z * (2 * ((2 * z + 2) + 1)^2) + certP17 z * (2 * ((2 * z + 2) + 1)^2) + certP18 z * (2 * ((2 * z + 2) + 1)^2) = (z + 3) * (16*(2 + z)^2*(3 + z)*(3 + 2*z)^2*(5 + 2*z)^2*(-5543040 - 487964*z + 78563984*z^2 + 229526554*z^3 + 325846005*z^4 + 284054698*z^5 + 165789363*z^6 + 67385886*z^7 + 19359535*z^8 + 3917758*z^9 + 545913*z^10 + 49788*z^11 + 2672*z^12 + 64*z^13)) := by unfold certP0 certP1 certP2 certP3 certP4 certP5 certP14 certP15 certP16 certP17 certP18; ring
  have hc_b2 : certP4 z * (1) + certP5 z * (1) + certP6 z * (-(2 * (2 * z + 4) + 1)) + certP7 z * (-(2 * (2 * z + 4) + 1)) + certP8 z * ((2 * z + 5)^2) + certP9 z * ((2 * z + 5)^2) + certP19 z * (-(2 * (2 * z + 3) + 1)) + certP20 z * (2 * ((2 * z + 4) + 1)^2) + certP21 z * (2 * ((2 * z + 4) + 1)^2) + certP22 z * (2 * ((2 * z + 4) + 1)^2) = (z + 3) * (-4*(3 + z)*(5 + 2*z)^2*(-250467360 - 946158512*z - 562569136*z^2 + 3271711596*z^3 + 9313604242*z^4 + 12741784568*z^5 + 11118771121*z^6 + 6753094929*z^7 + 2966908118*z^8 + 959068672*z^9 + 228837227*z^10 + 39928763*z^11 + 4969164*z^12 + 419248*z^13 + 21568*z^14 + 512*z^15)) := by unfold certP4 certP5 certP6 certP7 certP8 certP9 certP19 certP20 certP21 certP22; ring
  have hc_b3 : certP8 z * (1) + certP9 z * (1) + certP10 z * (-(2 * (2 * z + 6) + 1)) + certP11 z * ((2 * z + 7)^2) + certP23 z * (-(2 * (2 * z + 5) + 1)) + certP24 z * (2 * ((2 * z + 6) + 1)^2) + certP25 z * (2 * ((2 * z + 6) + 1)^2) = (z + 3) * (2*(-1300242000 - 6360099840*z - 10812498240*z^2 - 778719870*z^3 + 27672902302*z^4 + 55047935941*z^5 + 60004107039*z^6 + 43766004538*z^7 + 22820793074*z^8 + 8747566435*z^9 + 2488583381*z^10 + 523718876*z^11 + 80260596*z^12 + 8677944*z^13 + 624800*z^14 + 26752*z^15 + 512*z^16)) := by unfold certP8 certP9 certP10 certP11 certP23 certP24 certP25; ring
  have hc_b4 : certP11 z * (1) = (z + 3) * (-3*(4 + z)*(8 + 3*z)*(10 + 3*z)*(-15900 - 61278*z - 68928*z^2 + 48699*z^3 + 204716*z^4 + 233810*z^5 + 143536*z^6 + 52389*z^7 + 11324*z^8 + 1328*z^9 + 64*z^10)) := by unfold certP11; ring
  have hmul : (z + 3) * ((-64*(1 + z)^2*(2 + z)^2*(3 + z)*(1 + 2*z)^2*(3 + 2*z)^2*(5 + 2*z)^2*(549760 + 3266000*z + 7264534*z^2 + 8663374*z^3 + 6333869*z^4 + 3012795*z^5 + 952323*z^6 + 198469*z^7 + 26156*z^8 + 1968*z^9 + 64*z^10)) * b0 + (16*(2 + z)^2*(3 + z)*(3 + 2*z)^2*(5 + 2*z)^2*(-5543040 - 487964*z + 78563984*z^2 + 229526554*z^3 + 325846005*z^4 + 284054698*z^5 + 165789363*z^6 + 67385886*z^7 + 19359535*z^8 + 3917758*z^9 + 545913*z^10 + 49788*z^11 + 2672*z^12 + 64*z^13)) * b1 + (-4*(3 + z)*(5 + 2*z)^2*(-250467360 - 946158512*z - 562569136*z^2 + 3271711596*z^3 + 9313604242*z^4 + 12741784568*z^5 + 11118771121*z^6 + 6753094929*z^7 + 2966908118*z^8 + 959068672*z^9 + 228837227*z^10 + 39928763*z^11 + 4969164*z^12 + 419248*z^13 + 21568*z^14 + 512*z^15)) * b2 + (2*(-1300242000 - 6360099840*z - 10812498240*z^2 - 778719870*z^3 + 27672902302*z^4 + 55047935941*z^5 + 60004107039*z^6 + 43766004538*z^7 + 22820793074*z^8 + 8747566435*z^9 + 2488583381*z^10 + 523718876*z^11 + 80260596*z^12 + 8677944*z^13 + 624800*z^14 + 26752*z^15 + 512*z^16)) * b3 + (-3*(4 + z)*(8 + 3*z)*(10 + 3*z)*(-15900 - 61278*z - 68928*z^2 + 48699*z^3 + 204716*z^4 + 233810*z^5 + 143536*z^6 + 52389*z^7 + 11324*z^8 + 1328*z^9 + 64*z^10)) * b4) = 0 := by
    have hrearr : (z + 3) * ((-64*(1 + z)^2*(2 + z)^2*(3 + z)*(1 + 2*z)^2*(3 + 2*z)^2*(5 + 2*z)^2*(549760 + 3266000*z + 7264534*z^2 + 8663374*z^3 + 6333869*z^4 + 3012795*z^5 + 952323*z^6 + 198469*z^7 + 26156*z^8 + 1968*z^9 + 64*z^10)) * b0 + (16*(2 + z)^2*(3 + z)*(3 + 2*z)^2*(5 + 2*z)^2*(-5543040 - 487964*z + 78563984*z^2 + 229526554*z^3 + 325846005*z^4 + 284054698*z^5 + 165789363*z^6 + 67385886*z^7 + 19359535*z^8 + 3917758*z^9 + 545913*z^10 + 49788*z^11 + 2672*z^12 + 64*z^13)) * b1 + (-4*(3 + z)*(5 + 2*z)^2*(-250467360 - 946158512*z - 562569136*z^2 + 3271711596*z^3 + 9313604242*z^4 + 12741784568*z^5 + 11118771121*z^6 + 6753094929*z^7 + 2966908118*z^8 + 959068672*z^9 + 228837227*z^10 + 39928763*z^11 + 4969164*z^12 + 419248*z^13 + 21568*z^14 + 512*z^15)) * b2 + (2*(-1300242000 - 6360099840*z - 10812498240*z^2 - 778719870*z^3 + 27672902302*z^4 + 55047935941*z^5 + 60004107039*z^6 + 43766004538*z^7 + 22820793074*z^8 + 8747566435*z^9 + 2488583381*z^10 + 523718876*z^11 + 80260596*z^12 + 8677944*z^13 + 624800*z^14 + 26752*z^15 + 512*z^16)) * b3 + (-3*(4 + z)*(8 + 3*z)*(10 + 3*z)*(-15900 - 61278*z - 68928*z^2 + 48699*z^3 + 204716*z^4 + 233810*z^5 + 143536*z^6 + 52389*z^7 + 11324*z^8 + 1328*z^9 + 64*z^10)) * b4) = certP0 z * ((b1) + (2 * z + 1)^2 * (b0 - a_0_0) - (2 * (2 * z + 1) + 1) * (f0) - a_1_0 + a_1_1) + certP1 z * ((b1 - a_2_1) + (2 * z + 1)^2 * (b0 - a_0_0 - a_0_1) - (2 * (2 * z + 1) + 1) * (f0 - a_1_1) - a_1_1 + a_1_2) + certP2 z * ((f1) + (2 * z + 2)^2 * (f0 - a_1_1) - (2 * (2 * z + 2) + 1) * (b1 - a_2_1) - a_2_1 + a_2_2) + certP3 z * ((f1 - a_3_2) + (2 * z + 2)^2 * (f0 - a_1_1 - a_1_2) - (2 * (2 * z + 2) + 1) * (b1 - a_2_1 - a_2_2) - a_2_2 + a_2_3) + certP4 z * ((b2) + (2 * z + 3)^2 * (b1 - a_2_1) - (2 * (2 * z + 3) + 1) * (f1) - a_3_1 + a_3_2) + certP5 z * ((b2 - a_4_2) + (2 * z + 3)^2 * (b1 - a_2_1 - a_2_2) - (2 * (2 * z + 3) + 1) * (f1 - a_3_2) - a_3_2 + a_3_3) + certP6 z * ((f2) + (2 * z + 4)^2 * (f1 - a_3_2) - (2 * (2 * z + 4) + 1) * (b2 - a_4_2) - a_4_2 + a_4_3) + certP7 z * ((f2 - a_5_3) + (2 * z + 4)^2 * (f1 - a_3_2 - a_3_3) - (2 * (2 * z + 4) + 1) * (b2 - a_4_2 - a_4_3) - a_4_3 + a_4_4) + certP8 z * ((b3) + (2 * z + 5)^2 * (b2 - a_4_2) - (2 * (2 * z + 5) + 1) * (f2) - a_5_2 + a_5_3) + certP9 z * ((b3 - a_6_3) + (2 * z + 5)^2 * (b2 - a_4_2 - a_4_3) - (2 * (2 * z + 5) + 1) * (f2 - a_5_3) - a_5_3 + a_5_4) + certP10 z * ((f3) + (2 * z + 6)^2 * (f2 - a_5_3) - (2 * (2 * z + 6) + 1) * (b3 - a_6_3) - a_6_3 + a_6_4) + certP11 z * ((b4) + (2 * z + 7)^2 * (b3 - a_6_3) - (2 * (2 * z + 7) + 1) * (f3) - a_7_3 + a_7_4) + certP12 z * (((2 * z + 0) + 1)^2 * (2 * (b0) - a_0_0) - (2 * (2 * z + 0) + 1) * (f0 + a_1_0) + ((2 * z + 0) + (z + 0)) * a_1_0) + certP13 z * (((2 * z + 0) + 1)^2 * (2 * (b0 - a_0_0) - a_0_1) - (2 * (2 * z + 0) + 1) * (f0) + ((2 * z + 0) + (z + 1)) * a_1_1) + certP14 z * (((2 * z + 1) + 1)^2 * (2 * (f0) - a_1_1) - (2 * (2 * z + 1) + 1) * (b1) + ((2 * z + 1) + (z + 1)) * a_2_1) + certP15 z * (((2 * z + 1) + 1)^2 * (2 * (f0 - a_1_1) - a_1_2) - (2 * (2 * z + 1) + 1) * (b1 - a_2_1) + ((2 * z + 1) + (z + 2)) * a_2_2) + certP16 z * (((2 * z + 2) + 1)^2 * (2 * (b1) - a_2_1) - (2 * (2 * z + 2) + 1) * (f1 + a_3_1) + ((2 * z + 2) + (z + 1)) * a_3_1) + certP17 z * (((2 * z + 2) + 1)^2 * (2 * (b1 - a_2_1) - a_2_2) - (2 * (2 * z + 2) + 1) * (f1) + ((2 * z + 2) + (z + 2)) * a_3_2) + certP18 z * (((2 * z + 2) + 1)^2 * (2 * (b1 - a_2_1 - a_2_2) - a_2_3) - (2 * (2 * z + 2) + 1) * (f1 - a_3_2) + ((2 * z + 2) + (z + 3)) * a_3_3) + certP19 z * (((2 * z + 3) + 1)^2 * (2 * (f1 - a_3_2) - a_3_3) - (2 * (2 * z + 3) + 1) * (b2 - a_4_2) + ((2 * z + 3) + (z + 3)) * a_4_3) + certP20 z * (((2 * z + 4) + 1)^2 * (2 * (b2) - a_4_2) - (2 * (2 * z + 4) + 1) * (f2 + a_5_2) + ((2 * z + 4) + (z + 2)) * a_5_2) + certP21 z * (((2 * z + 4) + 1)^2 * (2 * (b2 - a_4_2) - a_4_3) - (2 * (2 * z + 4) + 1) * (f2) + ((2 * z + 4) + (z + 3)) * a_5_3) + certP22 z * (((2 * z + 4) + 1)^2 * (2 * (b2 - a_4_2 - a_4_3) - a_4_4) - (2 * (2 * z + 4) + 1) * (f2 - a_5_3) + ((2 * z + 4) + (z + 4)) * a_5_4) + certP23 z * (((2 * z + 5) + 1)^2 * (2 * (f2 - a_5_3) - a_5_4) - (2 * (2 * z + 5) + 1) * (b3 - a_6_3) + ((2 * z + 5) + (z + 4)) * a_6_4) + certP24 z * (((2 * z + 6) + 1)^2 * (2 * (b3) - a_6_3) - (2 * (2 * z + 6) + 1) * (f3 + a_7_3) + ((2 * z + 6) + (z + 3)) * a_7_3) + certP25 z * (((2 * z + 6) + 1)^2 * (2 * (b3 - a_6_3) - a_6_4) - (2 * (2 * z + 6) + 1) * (f3) + ((2 * z + 6) + (z + 4)) * a_7_4) := by
      linear_combination -(a_0_0 * hc_a_0_0 + a_0_1 * hc_a_0_1 + a_1_0 * hc_a_1_0 + a_1_1 * hc_a_1_1 + a_1_2 * hc_a_1_2 + a_2_1 * hc_a_2_1 + a_2_2 * hc_a_2_2 + a_2_3 * hc_a_2_3 + a_3_1 * hc_a_3_1 + a_3_2 * hc_a_3_2 + a_3_3 * hc_a_3_3 + a_4_2 * hc_a_4_2 + a_4_3 * hc_a_4_3 + a_4_4 * hc_a_4_4 + a_5_2 * hc_a_5_2 + a_5_3 * hc_a_5_3 + a_5_4 * hc_a_5_4 + a_6_3 * hc_a_6_3 + a_6_4 * hc_a_6_4 + a_7_3 * hc_a_7_3 + a_7_4 * hc_a_7_4 + f0 * hc_f0 + f1 * hc_f1 + f2 * hc_f2 + f3 * hc_f3 + b0 * hc_b0 + b1 * hc_b1 + b2 * hc_b2 + b3 * hc_b3 + b4 * hc_b4)
    rw [hrearr]; exact hcomb
  have hnz : z + 3 ≠ 0 := by dsimp only [z]; omega
  have hzero := (mul_eq_zero.mp hmul).resolve_left hnz
  have hb0 : 2 * n + 0 = 2 * n := by omega
  have hb0' : n + 0 = n := by omega
  have hb1 : 2 * (n + 1) = 2 * n + 2 := by omega
  have hb2 : 2 * (n + 2) = 2 * n + 4 := by omega
  have hb3 : 2 * (n + 3) = 2 * n + 6 := by omega
  have hb4 : 2 * (n + 4) = 2 * n + 8 := by omega
  dsimp only [z, b0, b1, b2, b3, b4] at hzero
  rw [hb0, hb0'] at hzero
  rw [hb1, hb2, hb3, hb4]
  linear_combination hzero

end OMA_A269021

theorem OMA.solution : type_of% @OMA.S_oeis_a269021.main := by
  intro n
  simp only [OMA_A269021.a_eq_BZ]
  exact OMA_A269021.kk_from_S1_S2 OMA_A269021.aZ OMA_A269021.BZ
    OMA_A269021.BZ_step OMA_A269021.BZ_S1 OMA_A269021.BZ_S2 n
