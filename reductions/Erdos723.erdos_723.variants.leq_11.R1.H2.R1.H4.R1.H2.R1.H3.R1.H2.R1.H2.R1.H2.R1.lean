import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1
import Mathlib.Data.List.FinRange
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum

-- Credit: @LordMike
-- Port of reductions/Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.lean by its author onto the identical hypothesis statement Erdos723.erdos_723.variants.leq_11.R1.H2.R1.H4.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.

/-! Split the two four-support weight-19 layouts and fix the unique forced
three-secant through point 0 together with its eight zero-heavy exterior points. -/

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1

open Finset

def H1 : Prop :=
  let R := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
  let P := Fin 19 ⊕ Fin 92
  ∀ (i : Fin 2) (M : R → P → Bool),
    let D (p : Fin 19) := ((([[[0,1,2,3],[0,4],[0,5],[1,4],[1,5],[2,4],[2,5],[3,4],[3,5],[4,5],[0],[0],[1],[1],[2],[2],[3],[3],[]],[[0,1,2,3],[0,4],[0,5],[1,4],[1,5],[2,4],[2,5],[3,4],[3,5],[0],[0],[1],[1],[2],[2],[3],[3],[4],[5]]] : List (List (List (Fin 6))))[i.val]!)[p.val]!).toFinset
    let E (q : Fin 92) :=
      let double := i = 1
      let blocks := (List.finRange 6).flatMap fun a => List.replicate (if double ∧ 4 ≤ a.val then 5 else 6) [a]
      (((if double then [[4,5]] else []) ++ blocks)[q.val]!).toFinset
    (∀ l, (univ.filter fun p => M l p = true).card = 11) →
    (∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true) →
    (∀ b : Fin 37, (univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true).card = 3) →
    (∀ p : Fin 19, (univ.filter fun b : Fin 37 => M (.inr (.inl b)) (.inl p) = true).card + 2*(D p).card = 9) →
    (∀ p : Fin 19, (univ.filter fun a : Fin 6 => M (.inl a) (.inl p) = true) = D p) →
    (∀ q : Fin 92, (univ.filter fun a : Fin 6 => M (.inl a) (.inr q) = true) = E q) →
    ∃ (σ : Equiv.Perm (Fin 37)) (ε : Equiv.Perm (Fin 92)),
      (∀ q, E (ε q) = E q) ∧
      (∀ p : Fin 19, M (.inr (.inl (σ 0))) (.inl p) = decide (p = 0 ∨ p = (if i = 0 then 9 else 17) ∨ p = 18)) ∧
      (∀ q : Fin 92, M (.inr (.inl (σ 0))) (.inr (ε q)) = decide ((if i = 0 then 36 else 35) ≤ q.val ∧ q.val < (if i = 0 then 44 else 43)))

def H2 : Prop :=
  let R := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
  let P := Fin 19 ⊕ Fin 92
  let D (p : Fin 19) := (([[0,1,2,3],[0,4],[0,5],[1,4],[1,5],[2,4],[2,5],[3,4],[3,5],[4,5],[0],[0],[1],[1],[2],[2],[3],[3],[]] : List (List (Fin 6)))[p.val]!).toFinset
  let E (q : Fin 92) := (((List.finRange 6).flatMap fun a => List.replicate 6 [a])[q.val]!).toFinset
  let g (c : Fin 68) := ((List.finRange 19).flatMap fun p => List.replicate ((D p).card + 2) p)[c.val]!
  ¬ ∃ M : R → P → Bool,
    (∀ l, (univ.filter fun p => M l p = true).card = 11) ∧
    (∀ p, (univ.filter fun l => M l p = true).card = 11) ∧
    (∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true) ∧
    (∀ p q, p ≠ q → ∃! l, M l p = true ∧ M l q = true) ∧
    (∀ a : Fin 6, (univ.filter fun p : Fin 19 => M (.inl a) (.inl p) = true).card = 5) ∧
    (∀ b : Fin 37, (univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true).card = 3) ∧
    (∀ c : Fin 68, (univ.filter fun p : Fin 19 => M (.inr (.inr c)) (.inl p) = true).card = 1) ∧
    (∀ p : Fin 19, (univ.filter fun b : Fin 37 => M (.inr (.inl b)) (.inl p) = true).card + 2*(D p).card = 9) ∧
    (∀ q : Fin 92, (univ.filter fun b : Fin 37 => M (.inr (.inl b)) (.inr q) = true).card + 2*(E q).card = 4) ∧
    (∀ p : Fin 19, (univ.filter fun a : Fin 6 => M (.inl a) (.inl p) = true) = D p) ∧
    (∀ q : Fin 92, (univ.filter fun a : Fin 6 => M (.inl a) (.inr q) = true) = E q) ∧
    (∀ c p, M (.inr (.inr c)) (.inl p) = decide (g c = p)) ∧
    (∀ p : Fin 19, M (.inr (.inl 0)) (.inl p) = decide (p = 0 ∨ p = 9 ∨ p = 18)) ∧
    (∀ q : Fin 92, M (.inr (.inl 0)) (.inr q) = decide (36 ≤ q.val ∧ q.val < 44))

def H3 : Prop :=
  let R := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
  let P := Fin 19 ⊕ Fin 92
  let D (p : Fin 19) := (([[0,1,2,3],[0,4],[0,5],[1,4],[1,5],[2,4],[2,5],[3,4],[3,5],[0],[0],[1],[1],[2],[2],[3],[3],[4],[5]] : List (List (Fin 6)))[p.val]!).toFinset
  let E (q : Fin 92) := (([[4,5]] ++ (List.finRange 6).flatMap fun a => List.replicate (if 4 ≤ a.val then 5 else 6) [a])[q.val]!).toFinset
  let g (c : Fin 68) := ((List.finRange 19).flatMap fun p => List.replicate ((D p).card + 2) p)[c.val]!
  ¬ ∃ M : R → P → Bool,
    (∀ l, (univ.filter fun p => M l p = true).card = 11) ∧
    (∀ p, (univ.filter fun l => M l p = true).card = 11) ∧
    (∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true) ∧
    (∀ p q, p ≠ q → ∃! l, M l p = true ∧ M l q = true) ∧
    (∀ a : Fin 6, (univ.filter fun p : Fin 19 => M (.inl a) (.inl p) = true).card = 5) ∧
    (∀ b : Fin 37, (univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true).card = 3) ∧
    (∀ c : Fin 68, (univ.filter fun p : Fin 19 => M (.inr (.inr c)) (.inl p) = true).card = 1) ∧
    (∀ p : Fin 19, (univ.filter fun b : Fin 37 => M (.inr (.inl b)) (.inl p) = true).card + 2*(D p).card = 9) ∧
    (∀ q : Fin 92, (univ.filter fun b : Fin 37 => M (.inr (.inl b)) (.inr q) = true).card + 2*(E q).card = 4) ∧
    (∀ p : Fin 19, (univ.filter fun a : Fin 6 => M (.inl a) (.inl p) = true) = D p) ∧
    (∀ q : Fin 92, (univ.filter fun a : Fin 6 => M (.inl a) (.inr q) = true) = E q) ∧
    (∀ c p, M (.inr (.inr c)) (.inl p) = decide (g c = p)) ∧
    (∀ p : Fin 19, M (.inr (.inl 0)) (.inl p) = decide (p = 0 ∨ p = 17 ∨ p = 18)) ∧
    (∀ q : Fin 92, M (.inr (.inl 0)) (.inr q) = decide (35 ≤ q.val ∧ q.val < 43))

lemma card_filter_relabel {X Y : Type} [Fintype X] [Fintype Y]
    (e : X ≃ Y) (P : Y → Prop) [DecidablePred P] :
    (Finset.univ.filter fun x => P (e x)).card = (Finset.univ.filter P).card := by
  have mapped := Finset.filter_map (s := Finset.univ) (p := P) (f := e.toEmbedding)
  rw [Finset.map_univ_equiv] at mapped
  rw [mapped, Finset.card_map]
  rfl

lemma unique_relabel {X Y : Type} (e : X ≃ Y) (P : Y → Prop)
    (h : ∃! y, P y) : ∃! x, P (e x) := by
  obtain ⟨y, yes, only⟩ := h
  refine ⟨e.symm y, ?_, ?_⟩
  · simpa only [Equiv.apply_symm_apply] using yes
  · intro x hx
    apply e.injective
    simpa only [Equiv.apply_symm_apply] using only (e x) hx

theorem main : H1 → H2 → H3 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro normalize no0 no1
  unfold OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2
  dsimp only
  rintro ⟨i, M, rows, cols, rowPairs, colPairs, five, three, one, inside, outside, supD, supE, shortG⟩
  classical
  have inside' : ∀ p : Fin 19,
      (univ.filter fun b : Fin 37 => M (.inr (.inl b)) (.inl p) = true).card +
      2 * (((([[[0,1,2,3],[0,4],[0,5],[1,4],[1,5],[2,4],[2,5],[3,4],[3,5],[4,5],[0],[0],[1],[1],[2],[2],[3],[3],[]],[[0,1,2,3],[0,4],[0,5],[1,4],[1,5],[2,4],[2,5],[3,4],[3,5],[0],[0],[1],[1],[2],[2],[3],[3],[4],[5]]] : List (List (List (Fin 6))))[i.val]!)[p.val]!).toFinset).card = 9 := by
    intro p
    simpa [supD p] using inside p
  obtain ⟨σ, ε, hE, hT0, hQ0⟩ := normalize i M rows rowPairs three inside' supD supE
  let r := Equiv.sumCongr (Equiv.refl (Fin 6)) (Equiv.sumCongr σ (Equiv.refl (Fin 68)))
  let c := Equiv.sumCongr (Equiv.refl (Fin 19)) ε
  let N (l : Fin 6 ⊕ (Fin 37 ⊕ Fin 68)) (p : Fin 19 ⊕ Fin 92) := M (r l) (c p)
  have hRows : ∀ l, (univ.filter fun p => N l p = true).card = 11 := fun l =>
    (card_filter_relabel c (fun p => M (r l) p = true)).trans (rows (r l))
  have hCols : ∀ p, (univ.filter fun l => N l p = true).card = 11 := fun p =>
    (card_filter_relabel r (fun l => M l (c p) = true)).trans (cols (c p))
  have hRP : ∀ l m, l ≠ m → ∃! p, N l p = true ∧ N m p = true := fun l m ne =>
    unique_relabel c _ (rowPairs (r l) (r m) (fun eq => ne (r.injective eq)))
  have hCP : ∀ p q, p ≠ q → ∃! l, N l p = true ∧ N l q = true := fun p q ne =>
    unique_relabel r _ (colPairs (c p) (c q) (fun eq => ne (c.injective eq)))
  have hBIn : ∀ p : Fin 19, (univ.filter fun b : Fin 37 => N (.inr (.inl b)) (.inl p) = true).card =
      (univ.filter fun b : Fin 37 => M (.inr (.inl b)) (.inl p) = true).card := fun p =>
    card_filter_relabel σ (fun b => M (.inr (.inl b)) (.inl p) = true)
  have hBOut : ∀ q : Fin 92, (univ.filter fun b : Fin 37 => N (.inr (.inl b)) (.inr q) = true).card =
      (univ.filter fun b : Fin 37 => M (.inr (.inl b)) (.inr (ε q)) = true).card := fun q =>
    card_filter_relabel σ (fun b => M (.inr (.inl b)) (.inr (ε q)) = true)
  have hSupE : ∀ q : Fin 92, (univ.filter fun a : Fin 6 => N (.inl a) (.inr q) = true) =
      (((if i = 1 then [[4,5]] else []) ++ (List.finRange 6).flatMap fun a =>
        List.replicate (if i = 1 ∧ 4 ≤ a.val then 5 else 6) [a])[q.val]!).toFinset := by
    intro q
    exact (supE (ε q)).trans (hE q)
  have hOut : ∀ q : Fin 92, (univ.filter fun b : Fin 37 => N (.inr (.inl b)) (.inr q) = true).card +
      2 * ((((if i = 1 then [[4,5]] else []) ++ (List.finRange 6).flatMap fun a =>
        List.replicate (if i = 1 ∧ 4 ≤ a.val then 5 else 6) [a])[q.val]!).toFinset).card = 4 := by
    intro q
    have h2 : (univ.filter fun a : Fin 6 => M (.inl a) (.inr (ε q)) = true) =
        (((if i = 1 then [[4,5]] else []) ++ (List.finRange 6).flatMap fun a =>
          List.replicate (if i = 1 ∧ 4 ≤ a.val then 5 else 6) [a])[q.val]!).toFinset := hSupE q
    rw [hBOut q, ← h2]
    exact outside (ε q)
  fin_cases i
  · apply no0
    refine ⟨N, hRows, hCols, hRP, hCP, five, fun b => three (σ b), one, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p; rw [hBIn p]; simpa using inside' p
    · intro q; simpa using hOut q
    · intro p; simpa [N, r, c] using supD p
    · intro q; simpa using hSupE q
    · intro k p; simpa [N, r, c] using shortG k p
    · intro p; simpa [N, r, c] using hT0 p
    · intro q; simpa [N, r, c] using hQ0 q
  · apply no1
    refine ⟨N, hRows, hCols, hRP, hCP, five, fun b => three (σ b), one, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p; rw [hBIn p]; simpa using inside' p
    · intro q; simpa using hOut q
    · intro p; simpa [N, r, c] using supD p
    · intro q; simpa using hSupE q
    · intro k p; simpa [N, r, c] using shortG k p
    · intro p; simpa [N, r, c] using hT0 p
    · intro q; simpa [N, r, c] using hQ0 q

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
