import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1
import Mathlib.Data.List.FinRange
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum

-- Credit: @LordMike
-- Port of reductions/Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.lean by its author onto the identical hypothesis statement Erdos723.erdos_723.variants.leq_11.R1.H2.R1.H4.R1.H2.R1.H3.R1.H3.R1.H2.R1.H2.

/-! Fix the four forced three-secants through the degree-four and degree-three
interior points of the 4+3 weight-19 layout, together with the eight exterior
zero-heavy points on the unique three-secant through point 0. -/

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1

open Finset

def H1 : Prop :=
  let R := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
  let P := Fin 19 ⊕ Fin 92
  let D (p : Fin 19) := (([[0,1,2,3],[0,4,5],[1,4],[1,5],[2,4],[2,5],[3,4],[3,5],[0],[0],[0],[1],[1],[2],[2],[3],[3],[4],[5]] : List (List (Fin 6)))[p.val]!).toFinset
  let E (q : Fin 92) := (((List.finRange 6).flatMap fun a => List.replicate 6 [a])[q.val]!).toFinset
  let g (c : Fin 68) := ((List.finRange 19).flatMap fun p => List.replicate ((D p).card + 2) p)[c.val]!
  ∀ M : R → P → Bool,
    (∀ l, (univ.filter fun p => M l p = true).card = 11) →
    (∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true) →
    (∀ p q, p ≠ q → ∃! l, M l p = true ∧ M l q = true) →
    (∀ b : Fin 37, (univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true).card = 3) →
    (∀ c : Fin 68, (univ.filter fun p : Fin 19 => M (.inr (.inr c)) (.inl p) = true).card = 1) →
    (∀ p : Fin 19, (univ.filter fun b : Fin 37 => M (.inr (.inl b)) (.inl p) = true).card + 2*(D p).card = 9) →
    (∀ p : Fin 19, (univ.filter fun a : Fin 6 => M (.inl a) (.inl p) = true) = D p) →
    (∀ q : Fin 92, (univ.filter fun a : Fin 6 => M (.inl a) (.inr q) = true) = E q) →
    (∀ c p, M (.inr (.inr c)) (.inl p) = decide (g c = p)) →
    ∃ (σ : Equiv.Perm (Fin 37)) (π : Equiv.Perm (Fin 19)) (ε : Equiv.Perm (Fin 92)) (ρ : Equiv.Perm (Fin 68)),
      (∀ p, D (π p) = D p) ∧ (∀ q, E (ε q) = E q) ∧ (∀ c, g (ρ c) = π (g c)) ∧
      (∀ p, M (.inr (.inl (σ 0))) (.inl (π p)) = decide (p = 0 ∨ p = 17 ∨ p = 18)) ∧
      (∀ p, M (.inr (.inl (σ 1))) (.inl (π p)) = decide (p = 1 ∨ p = 11 ∨ p = 13)) ∧
      (∀ p, M (.inr (.inl (σ 2))) (.inl (π p)) = decide (p = 1 ∨ p = 12 ∨ p = 15)) ∧
      (∀ p, M (.inr (.inl (σ 3))) (.inl (π p)) = decide (p = 1 ∨ p = 14 ∨ p = 16)) ∧
      (∀ q, M (.inr (.inl (σ 0))) (.inr (ε q)) = decide (36 ≤ q.val ∧ q.val < 44)) ∧
      M (.inr (.inl (σ 1))) (.inr (ε 36)) = true ∧
      M (.inr (.inl (σ 2))) (.inr (ε 37)) = true ∧
      M (.inr (.inl (σ 3))) (.inr (ε 38)) = true

def H2 : Prop :=
  let R := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
  let P := Fin 19 ⊕ Fin 92
  let D (p : Fin 19) := (([[0,1,2,3],[0,4,5],[1,4],[1,5],[2,4],[2,5],[3,4],[3,5],[0],[0],[0],[1],[1],[2],[2],[3],[3],[4],[5]] : List (List (Fin 6)))[p.val]!).toFinset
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
    (∀ p, M (.inr (.inl 0)) (.inl p) = decide (p = 0 ∨ p = 17 ∨ p = 18)) ∧
    (∀ p, M (.inr (.inl 1)) (.inl p) = decide (p = 1 ∨ p = 11 ∨ p = 13)) ∧
    (∀ p, M (.inr (.inl 2)) (.inl p) = decide (p = 1 ∨ p = 12 ∨ p = 15)) ∧
    (∀ p, M (.inr (.inl 3)) (.inl p) = decide (p = 1 ∨ p = 14 ∨ p = 16)) ∧
    (∀ q, M (.inr (.inl 0)) (.inr q) = decide (36 ≤ q.val ∧ q.val < 44)) ∧
    M (.inr (.inl 1)) (.inr 36) = true ∧
    M (.inr (.inl 2)) (.inr 37) = true ∧
    M (.inr (.inl 3)) (.inr 38) = true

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

theorem main : H1 → H2 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1.H2 := by
  intro normalize impossible
  unfold OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1.H2
  dsimp only
  rintro ⟨M, rows, cols, rowPairs, colPairs, five, three, one, inside, outside, supD, supE, shortG⟩
  classical
  have supE' : ∀ q : Fin 92, (univ.filter fun a : Fin 6 => M (.inl a) (.inr q) = true) =
      (((List.finRange 6).flatMap fun a => List.replicate 6 [a])[q.val]!).toFinset := by
    intro q
    simpa using supE q
  have inside' : ∀ p : Fin 19,
      (univ.filter fun b : Fin 37 => M (.inr (.inl b)) (.inl p) = true).card +
      2 * ((([[0,1,2,3],[0,4,5],[1,4],[1,5],[2,4],[2,5],[3,4],[3,5],[0],[0],[0],[1],[1],[2],[2],[3],[3],[4],[5]] : List (List (Fin 6)))[p.val]!).toFinset).card = 9 := by
    intro p
    simpa [supD p] using inside p
  obtain ⟨σ, π, ε, ρ, hD, hE, hG, hT0, hT1, hT2, hT3, hQ0, hQ1, hQ2, hQ3⟩ :=
    normalize M rows rowPairs colPairs three one inside' supD supE' shortG
  let r := Equiv.sumCongr (Equiv.refl (Fin 6)) (Equiv.sumCongr σ ρ)
  let c := Equiv.sumCongr π ε
  let N (l : Fin 6 ⊕ (Fin 37 ⊕ Fin 68)) (p : Fin 19 ⊕ Fin 92) := M (r l) (c p)
  apply impossible
  refine ⟨N, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hT0, hT1, hT2, hT3, hQ0, hQ1, hQ2, hQ3⟩
  · intro l
    exact (card_filter_relabel c (fun p => M (r l) p = true)).trans (rows (r l))
  · intro p
    exact (card_filter_relabel r (fun l => M l (c p) = true)).trans (cols (c p))
  · intro l m ne
    exact unique_relabel c _ (rowPairs (r l) (r m) (fun eq => ne (r.injective eq)))
  · intro p q ne
    exact unique_relabel r _ (colPairs (c p) (c q) (fun eq => ne (c.injective eq)))
  · intro a
    exact (card_filter_relabel π (fun p => M (.inl a) (.inl p) = true)).trans (five a)
  · intro b
    exact (card_filter_relabel π (fun p => M (.inr (.inl (σ b))) (.inl p) = true)).trans (three (σ b))
  · intro k
    exact (card_filter_relabel π (fun p => M (.inr (.inr (ρ k))) (.inl p) = true)).trans (one (ρ k))
  · intro p
    have hB : (univ.filter fun b : Fin 37 => N (.inr (.inl b)) (.inl p) = true).card =
        (univ.filter fun b : Fin 37 => M (.inr (.inl b)) (.inl (π p)) = true).card :=
      card_filter_relabel σ (fun b => M (.inr (.inl b)) (.inl (π p)) = true)
    rw [hB, ← hD p]
    exact inside' (π p)
  · intro q
    have hB : (univ.filter fun b : Fin 37 => N (.inr (.inl b)) (.inr q) = true).card =
        (univ.filter fun b : Fin 37 => M (.inr (.inl b)) (.inr (ε q)) = true).card :=
      card_filter_relabel σ (fun b => M (.inr (.inl b)) (.inr (ε q)) = true)
    rw [hB, ← hE q]
    simpa [supE' (ε q)] using outside (ε q)
  · intro p
    exact (supD (π p)).trans (hD p)
  · intro q
    exact (supE' (ε q)).trans (hE q)
  · intro k p
    change M (.inr (.inr (ρ k))) (.inl (π p)) = _
    rw [shortG (ρ k) (π p)]
    have hk := hG k
    dsimp only at hk ⊢
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    rw [hk]
    exact π.injective.eq_iff

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1
