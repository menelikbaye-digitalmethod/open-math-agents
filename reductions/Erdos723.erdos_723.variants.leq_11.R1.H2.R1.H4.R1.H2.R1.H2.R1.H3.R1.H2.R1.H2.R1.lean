import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1
import Mathlib.Data.List.FinRange
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum

-- Credit: @LordMike
-- Port of reductions/Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.lean by its author onto the identical hypothesis statement Erdos723.erdos_723.variants.leq_11.R1.H2.R1.H4.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.

/-! Split the four three- and four-triple weight-19 layouts into the four-triple
Pasch configuration (fixing four forced three-secants via twin swaps), the
empty-point three-triple layout, and the two double-exterior three-triple layouts. -/

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1

open Finset

def H1 : Prop :=
  let R := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
  let P := Fin 19 ⊕ Fin 92
  let D (p : Fin 19) := univ.filter fun a : Fin 6 =>
    (([7,25,42,52,33,18,12,1,1,2,2,4,4,8,8,16,16,32,32] : List Nat)[p.val]!).testBit a.val
  let g (c : Fin 68) := ((List.finRange 19).flatMap fun p => List.replicate ((D p).card + 2) p)[c.val]!
  ∀ M : R → P → Bool,
    (∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true) →
    (∀ b : Fin 37, (univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true).card = 3) →
    (∀ p : Fin 19, (univ.filter fun b : Fin 37 => M (.inr (.inl b)) (.inl p) = true).card + 2*(D p).card = 9) →
    (∀ p : Fin 19, (univ.filter fun a : Fin 6 => M (.inl a) (.inl p) = true) = D p) →
    ∃ (σ : Equiv.Perm (Fin 37)) (π : Equiv.Perm (Fin 19)) (ρ : Equiv.Perm (Fin 68)),
      (∀ p, D (π p) = D p) ∧ (∀ c, g (ρ c) = π (g c)) ∧
      (∀ p, M (.inr (.inl (σ 0))) (.inl (π p)) = decide (p = 0 ∨ p = 13 ∨ p = 15)) ∧
      (∀ p, M (.inr (.inl (σ 1))) (.inl (π p)) = decide (p = 0 ∨ p = 14 ∨ p = 17)) ∧
      (∀ p, M (.inr (.inl (σ 2))) (.inl (π p)) = decide (p = 0 ∨ p = 16 ∨ p = 18)) ∧
      (∀ p, M (.inr (.inl (σ 3))) (.inl (π p)) = decide (p = 1 ∨ p = 9 ∨ p = 11))

def H2 : Prop :=
  let R := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
  let P := Fin 19 ⊕ Fin 92
  let S (M : R → P → Bool) (p : P) := univ.filter fun a : Fin 6 => M (.inl a) p = true
  let B (M : R → P → Bool) (p : P) := (univ.filter fun b : Fin 37 => M (.inr (.inl b)) p = true).card
  let D (p : Fin 19) := univ.filter fun a : Fin 6 =>
    (([7,25,42,52,33,18,12,1,1,2,2,4,4,8,8,16,16,32,32] : List Nat)[p.val]!).testBit a.val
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
    (∀ p : Fin 19, B M (.inl p) + 2*(S M (.inl p)).card = 9) ∧
    (∀ q : Fin 92, B M (.inr q) + 2*(S M (.inr q)).card = 4) ∧
    (∀ p, S M (.inl p) = D p) ∧ (∀ q, S M (.inr q) = E q) ∧
    (∀ c p, M (.inr (.inr c)) (.inl p) = decide (g c = p)) ∧
    (∀ p, M (.inr (.inl 0)) (.inl p) = decide (p = 0 ∨ p = 13 ∨ p = 15)) ∧
    (∀ p, M (.inr (.inl 1)) (.inl p) = decide (p = 0 ∨ p = 14 ∨ p = 17)) ∧
    (∀ p, M (.inr (.inl 2)) (.inl p) = decide (p = 0 ∨ p = 16 ∨ p = 18)) ∧
    (∀ p, M (.inr (.inl 3)) (.inl p) = decide (p = 1 ∨ p = 9 ∨ p = 11))

def H3 : Prop :=
  let R := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
  let P := Fin 19 ⊕ Fin 92
  let S (M : R → P → Bool) (p : P) := univ.filter fun a : Fin 6 => M (.inl a) p = true
  let B (M : R → P → Bool) (p : P) := (univ.filter fun b : Fin 37 => M (.inr (.inl b)) p = true).card
  let D (p : Fin 19) := univ.filter fun a : Fin 6 =>
    (([7,25,42,33,18,12,20,36,48,1,1,2,2,4,8,8,16,32,0] : List Nat)[p.val]!).testBit a.val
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
    (∀ p : Fin 19, B M (.inl p) + 2*(S M (.inl p)).card = 9) ∧
    (∀ q : Fin 92, B M (.inr q) + 2*(S M (.inr q)).card = 4) ∧
    (∀ p, S M (.inl p) = D p) ∧ (∀ q, S M (.inr q) = E q) ∧
    ∀ c p, M (.inr (.inr c)) (.inl p) = decide (g c = p)

def H4 : Prop :=
  let R := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
  let P := Fin 19 ⊕ Fin 92
  let S (M : R → P → Bool) (p : P) := univ.filter fun a : Fin 6 => M (.inl a) p = true
  let B (M : R → P → Bool) (p : P) := (univ.filter fun b : Fin 37 => M (.inr (.inl b)) p = true).card
  ¬ ∃ i : Fin 2, ∃ M : R → P → Bool,
    let D (p : Fin 19) := univ.filter fun a : Fin 6 =>
      ((([[7,25,42,33,18,20,36,48,1,1,2,2,4,4,8,8,8,16,32],[7,25,42,33,18,12,36,48,1,1,2,2,4,4,8,8,16,16,32]] : List (List Nat))[i.val]!)[p.val]!).testBit a.val
    let d : List (Fin 6) := if i = 0 then [2,3] else [2,4]
    let E (q : Fin 92) := (([d] ++ (List.finRange 6).flatMap fun a => List.replicate (if d.contains a then 5 else 6) [a])[q.val]!).toFinset
    let g (c : Fin 68) := ((List.finRange 19).flatMap fun p => List.replicate ((D p).card + 2) p)[c.val]!
    (∀ l, (univ.filter fun p => M l p = true).card = 11) ∧
    (∀ p, (univ.filter fun l => M l p = true).card = 11) ∧
    (∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true) ∧
    (∀ p q, p ≠ q → ∃! l, M l p = true ∧ M l q = true) ∧
    (∀ a : Fin 6, (univ.filter fun p : Fin 19 => M (.inl a) (.inl p) = true).card = 5) ∧
    (∀ b : Fin 37, (univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true).card = 3) ∧
    (∀ c : Fin 68, (univ.filter fun p : Fin 19 => M (.inr (.inr c)) (.inl p) = true).card = 1) ∧
    (∀ p : Fin 19, B M (.inl p) + 2*(S M (.inl p)).card = 9) ∧
    (∀ q : Fin 92, B M (.inr q) + 2*(S M (.inr q)).card = 4) ∧
    (∀ p, S M (.inl p) = D p) ∧ (∀ q, S M (.inr q) = E q) ∧
    ∀ c p, M (.inr (.inr c)) (.inl p) = decide (g c = p)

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

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro normPasch noPasch noEmpty noDouble
  unfold OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2
  dsimp only
  rintro ⟨i, M, rows, cols, rowPairs, colPairs, five, three, one, inside, outside, supD, supE, shortG⟩
  classical
  fin_cases i
  · apply noEmpty
    refine ⟨M, rows, cols, rowPairs, colPairs, five, three, one, inside, outside, ?_, ?_, ?_⟩
    · intro p; simpa using supD p
    · intro q; simpa using supE q
    · intro c p; simpa using shortG c p
  · apply noDouble
    refine ⟨0, M, rows, cols, rowPairs, colPairs, five, three, one, inside, outside, ?_, ?_, ?_⟩
    · intro p; simpa using supD p
    · intro q; simpa using supE q
    · intro c p; simpa using shortG c p
  · apply noDouble
    refine ⟨1, M, rows, cols, rowPairs, colPairs, five, three, one, inside, outside, ?_, ?_, ?_⟩
    · intro p; simpa using supD p
    · intro q; simpa using supE q
    · intro c p; simpa using shortG c p
  · have supD3 : ∀ p : Fin 19, (univ.filter fun a : Fin 6 => M (.inl a) (.inl p) = true) =
        univ.filter fun a : Fin 6 => (([7,25,42,52,33,18,12,1,1,2,2,4,4,8,8,16,16,32,32] : List Nat)[p.val]!).testBit a.val := by
      intro p; simpa using supD p
    have inside3 : ∀ p : Fin 19, (univ.filter fun b : Fin 37 => M (.inr (.inl b)) (.inl p) = true).card +
        2 * (univ.filter fun a : Fin 6 => (([7,25,42,52,33,18,12,1,1,2,2,4,4,8,8,16,16,32,32] : List Nat)[p.val]!).testBit a.val).card = 9 := by
      intro p; simpa [supD3 p] using inside p
    obtain ⟨σ, π, ρ, hD, hG, hT0, hT1, hT2, hT3⟩ := normPasch M rowPairs three inside3 supD3
    let r := Equiv.sumCongr (Equiv.refl (Fin 6)) (Equiv.sumCongr σ ρ)
    let c := Equiv.sumCongr π (Equiv.refl (Fin 92))
    let N (l : Fin 6 ⊕ (Fin 37 ⊕ Fin 68)) (p : Fin 19 ⊕ Fin 92) := M (r l) (c p)
    apply noPasch
    refine ⟨N, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hT0, hT1, hT2, hT3⟩
    · intro l; exact (card_filter_relabel c (fun p => M (r l) p = true)).trans (rows (r l))
    · intro p; exact (card_filter_relabel r (fun l => M l (c p) = true)).trans (cols (c p))
    · intro l m ne; exact unique_relabel c _ (rowPairs (r l) (r m) (fun eq => ne (r.injective eq)))
    · intro p q ne; exact unique_relabel r _ (colPairs (c p) (c q) (fun eq => ne (c.injective eq)))
    · intro a; exact (card_filter_relabel π (fun p => M (.inl a) (.inl p) = true)).trans (five a)
    · intro b; exact (card_filter_relabel π (fun p => M (.inr (.inl (σ b))) (.inl p) = true)).trans (three (σ b))
    · intro k; exact (card_filter_relabel π (fun p => M (.inr (.inr (ρ k))) (.inl p) = true)).trans (one (ρ k))
    · intro p
      have hB : (univ.filter fun b : Fin 37 => N (.inr (.inl b)) (.inl p) = true).card =
          (univ.filter fun b : Fin 37 => M (.inr (.inl b)) (.inl (π p)) = true).card :=
        card_filter_relabel σ (fun b => M (.inr (.inl b)) (.inl (π p)) = true)
      have hS : (univ.filter fun a : Fin 6 => N (.inl a) (.inl p) = true) =
          (univ.filter fun a : Fin 6 => M (.inl a) (.inl (π p)) = true) := rfl
      dsimp only
      rw [hB, hS]
      exact inside (π p)
    · intro q
      have hB : (univ.filter fun b : Fin 37 => N (.inr (.inl b)) (.inr q) = true).card =
          (univ.filter fun b : Fin 37 => M (.inr (.inl b)) (.inr q) = true).card :=
        card_filter_relabel σ (fun b => M (.inr (.inl b)) (.inr q) = true)
      have hS : (univ.filter fun a : Fin 6 => N (.inl a) (.inr q) = true) =
          (univ.filter fun a : Fin 6 => M (.inl a) (.inr q) = true) := rfl
      dsimp only
      rw [hB, hS]
      exact outside q
    · intro p; exact (supD3 (π p)).trans (hD p)
    · intro q; simpa [N, r, c] using supE q
    · intro k p
      change M (.inr (.inr (ρ k))) (.inl (π p)) = _
      have hsh := shortG (ρ k) (π p)
      dsimp only at hsh
      rw [hsh]
      have hk := hG k
      dsimp only at hk ⊢
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      have hgk : ((List.finRange 19).flatMap fun q => List.replicate ((univ.filter fun a : Fin 6 =>
          ((([[7,25,42,33,18,12,20,36,48,1,1,2,2,4,8,8,16,32,0],[7,25,42,33,18,20,36,48,1,1,2,2,4,4,8,8,8,16,32],[7,25,42,33,18,12,36,48,1,1,2,2,4,4,8,8,16,16,32],[7,25,42,52,33,18,12,1,1,2,2,4,4,8,8,16,16,32,32]] : List (List Nat))[3]!)[q.val]!).testBit a.val).card + 2) q)[(ρ k).val]! =
          ((List.finRange 19).flatMap fun q => List.replicate ((univ.filter fun a : Fin 6 =>
          (([7,25,42,52,33,18,12,1,1,2,2,4,4,8,8,16,16,32,32] : List Nat)[q.val]!).testBit a.val).card + 2) q)[(ρ k).val]! := rfl
      rw [hgk, hk]
      exact π.injective.eq_iff

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
