import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Data.Finset.Card

/-!
The joining line of points 1 and 18 is a three-secant. Its third point
is one of the six singleton columns on heavy rows 1, 2, and 3.
Symmetries fixing the first three-secant identify those six choices.
-/

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1

open Finset

def H1 : Prop :=
  let R := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
  let P := Fin 19 ⊕ Fin 92
  let D (p : Fin 19) := (([[0,1,2,3],[0,4],[0,5],[1,4],[1,5],[2,4],[2,5],[3,4],[3,5],
    [0],[0],[1],[1],[2],[2],[3],[3],[4],[5]] : List (List (Fin 6)))[p.val]!).toFinset
  let E (q : Fin 92) := (([[4,5]] ++ (List.finRange 6).flatMap fun a =>
    List.replicate (if 4 ≤ a.val then 5 else 6) [a])[q.val]!).toFinset
  let g (c : Fin 68) := ((List.finRange 19).flatMap fun p => List.replicate ((D p).card + 2) p)[c.val]!
  ∀ M : R → P → Bool,
    (∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true) →
    (∀ p q, p ≠ q → ∃! l, M l p = true ∧ M l q = true) →
    (∀ b : Fin 37, (univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true).card = 3) →
    (∀ c : Fin 68, (univ.filter fun p : Fin 19 => M (.inr (.inr c)) (.inl p) = true).card = 1) →
    (∀ p : Fin 19, (univ.filter fun a : Fin 6 => M (.inl a) (.inl p) = true) = D p) →
    (∀ p : Fin 19, M (.inr (.inl 0)) (.inl p) = decide (p = 0 ∨ p = 17 ∨ p = 18)) →
    ∃ (α : Equiv.Perm (Fin 6)) (σ : Equiv.Perm (Fin 37)) (ρ : Equiv.Perm (Fin 68))
      (π : Equiv.Perm (Fin 19)) (ε : Equiv.Perm (Fin 92)),
      (∀ a p, α a ∈ D (π p) ↔ a ∈ D p) ∧
      (∀ a q, α a ∈ E (ε q) ↔ a ∈ E q) ∧
      (∀ c, g (ρ c) = π (g c)) ∧
      σ 0 = 0 ∧
      (∀ p, (π p = 0 ∨ π p = 17 ∨ π p = 18) ↔ (p = 0 ∨ p = 17 ∨ p = 18)) ∧
      (∀ q, (35 ≤ (ε q).val ∧ (ε q).val < 43) ↔ (35 ≤ q.val ∧ q.val < 43)) ∧
      (∀ p, M (.inr (.inl (σ 1))) (.inl (π p)) = decide (p = 1 ∨ p = 11 ∨ p = 18))

def H2 : Prop :=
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
    (∀ q : Fin 92, M (.inr (.inl 0)) (.inr q) = decide (35 ≤ q.val ∧ q.val < 43)) ∧
    (∀ p : Fin 19, M (.inr (.inl 1)) (.inl p) = decide (p = 1 ∨ p = 11 ∨ p = 18))

open OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1 (card_filter_relabel unique_relabel)

theorem main : H1 → H2 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro normalize exclude
  unfold OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H3
  dsimp only
  rintro ⟨M, rows, cols, rowPairs, colPairs, five, three, one, inside, outside,
    supD, supE, shortG, firstInside, firstOutside⟩
  obtain ⟨α, σ, ρ, π, ε, hD, hE, hG, hσ, hπ, hε, second⟩ :=
    normalize M rowPairs colPairs three one supD firstInside
  let r := Equiv.sumCongr α (Equiv.sumCongr σ ρ)
  let c := Equiv.sumCongr π ε
  let N (l : Fin 6 ⊕ (Fin 37 ⊕ Fin 68)) (p : Fin 19 ⊕ Fin 92) := M (r l) (c p)
  let D (p : Fin 19) := (([[0,1,2,3],[0,4],[0,5],[1,4],[1,5],[2,4],[2,5],[3,4],[3,5],
    [0],[0],[1],[1],[2],[2],[3],[3],[4],[5]] : List (List (Fin 6)))[p.val]!).toFinset
  let E (q : Fin 92) := (([[4,5]] ++ (List.finRange 6).flatMap fun a =>
    List.replicate (if 4 ≤ a.val then 5 else 6) [a])[q.val]!).toFinset
  have supD' (p : Fin 19) : (univ.filter fun a : Fin 6 => N (.inl a) (.inl p) = true) = D p := by
    ext a
    have hh := hD a p
    dsimp only at hh
    rw [← supD (π p)] at hh
    simp only [mem_filter, mem_univ, true_and]
    change M (.inl (α a)) (.inl (π p)) = true ↔ _
    simpa only [mem_filter, mem_univ, true_and] using hh
  have supE' (q : Fin 92) : (univ.filter fun a : Fin 6 => N (.inl a) (.inr q) = true) = E q := by
    ext a
    have hh := hE a q
    dsimp only at hh
    rw [← supE (ε q)] at hh
    simp only [mem_filter, mem_univ, true_and]
    change M (.inl (α a)) (.inr (ε q)) = true ↔ _
    simpa only [mem_filter, mem_univ, true_and] using hh
  apply exclude
  refine ⟨N, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, supD', supE', ?_, ?_, ?_, second⟩
  · intro l
    exact (card_filter_relabel c (fun p => M (r l) p = true)).trans (rows (r l))
  · intro p
    exact (card_filter_relabel r (fun l => M l (c p) = true)).trans (cols (c p))
  · intro l m h
    exact unique_relabel c _ (rowPairs (r l) (r m) (fun eq => h (r.injective eq)))
  · intro p q h
    exact unique_relabel r _ (colPairs (c p) (c q) (fun eq => h (c.injective eq)))
  · intro a
    exact (card_filter_relabel π (fun p : Fin 19 => M (.inl (α a)) (.inl p) = true)).trans (five (α a))
  · intro b
    exact (card_filter_relabel π (fun p : Fin 19 => M (.inr (.inl (σ b))) (.inl p) = true)).trans (three (σ b))
  · intro b
    exact (card_filter_relabel π (fun p : Fin 19 => M (.inr (.inr (ρ b))) (.inl p) = true)).trans (one (ρ b))
  · intro p
    have hB := card_filter_relabel σ (fun b : Fin 37 => M (.inr (.inl b)) (.inl (π p)) = true)
    have hA := card_filter_relabel α (fun a : Fin 6 => M (.inl a) (.inl (π p)) = true)
    change (univ.filter fun b : Fin 37 => N (.inr (.inl b)) (.inl p) = true).card +
      2 * (D p).card = 9
    rw [← supD' p]
    rw [show (univ.filter fun b : Fin 37 => N (.inr (.inl b)) (.inl p) = true).card = _ from hB,
        show (univ.filter fun a : Fin 6 => N (.inl a) (.inl p) = true).card = _ from hA, supD]
    exact inside (π p)
  · intro q
    have hB := card_filter_relabel σ (fun b : Fin 37 => M (.inr (.inl b)) (.inr (ε q)) = true)
    have hA := card_filter_relabel α (fun a : Fin 6 => M (.inl a) (.inr (ε q)) = true)
    change (univ.filter fun b : Fin 37 => N (.inr (.inl b)) (.inr q) = true).card +
      2 * (E q).card = 4
    rw [← supE' q]
    rw [show (univ.filter fun b : Fin 37 => N (.inr (.inl b)) (.inr q) = true).card = _ from hB,
        show (univ.filter fun a : Fin 6 => N (.inl a) (.inr q) = true).card = _ from hA, supE]
    exact outside (ε q)
  · intro b p
    change M (.inr (.inr (ρ b))) (.inl (π p)) = _
    rw [shortG]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    have h := hG b
    dsimp only at h
    rw [h]
    exact π.apply_eq_iff_eq
  · intro p
    change M (.inr (.inl (σ 0))) (.inl (π p)) = _
    rw [hσ, firstInside]
    apply Bool.eq_iff_iff.mpr
    simpa only [decide_eq_true_eq] using hπ p
  · intro q
    change M (.inr (.inl (σ 0))) (.inr (ε q)) = _
    rw [hσ, firstOutside]
    apply Bool.eq_iff_iff.mpr
    simpa only [decide_eq_true_eq] using hε q

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1
