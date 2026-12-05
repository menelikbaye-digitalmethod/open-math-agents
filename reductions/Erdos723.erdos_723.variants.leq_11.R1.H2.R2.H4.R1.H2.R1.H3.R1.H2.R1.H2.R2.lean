import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H2_R1
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sum
import Mathlib.Logic.Embedding.Basic

/-!
# Restrict the two weight-19 layouts to the heavy-line blocks

All nineteen inside points and every outside point on one of the six heavy lines
are retained. Each heavy line keeps its full degree and its intersection with every
other line. The remaining lines may lose exterior points.

The column blocks are those used by Lam, Thiel and Swiercz in Section 3 of
The Non-Existence of Finite Projective Planes of Order 10 (1989).
-/

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H2_R1_H2_R2

open Finset

/-- The layout in which all pairs of heavy lines meet inside. -/
def H1 : Prop :=
  let R := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
  let D (p : Fin 19) :=
    (([[0, 1, 2, 3], [0, 4], [0, 5], [1, 4], [1, 5], [2, 4], [2, 5], [3, 4], [3, 5],
       [4, 5], [0], [0], [1], [1], [2], [2], [3], [3], []] : List (List (Fin 6)))[p.val]!).toFinset
  ¬ ∃ (k : ℕ) (M : R → (Fin 19 ⊕ Fin k) → Bool),
    k ≤ 36 ∧
    (∀ l, (univ.filter fun p => M l p = true).card ≤ 11) ∧
    (∀ p, (univ.filter fun l => M l p = true).card = 11) ∧
    (∀ l m p q, l ≠ m → M l p = true → M m p = true →
      M l q = true → M m q = true → p = q) ∧
    (∀ a : Fin 6, ∀ l, Sum.inl a ≠ l →
      ∃! p, M (.inl a) p = true ∧ M l p = true) ∧
    (∀ p q, p ≠ q → ∃! l, M l p = true ∧ M l q = true) ∧
    (∀ a : Fin 6, (univ.filter fun q : Fin k => M (.inl a) (.inr q) = true).card = 6) ∧
    (∀ b : Fin 37, (univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true).card = 3) ∧
    (∀ c : Fin 68, (univ.filter fun p : Fin 19 => M (.inr (.inr c)) (.inl p) = true).card = 1) ∧
    (∀ p : Fin 19, (univ.filter fun b : Fin 37 => M (.inr (.inl b)) (.inl p) = true).card +
      2 * (D p).card = 9) ∧
    (∀ q : Fin k,
      let A := (univ.filter fun a : Fin 6 => M (.inl a) (.inr q) = true).card
      let B := (univ.filter fun b : Fin 37 => M (.inr (.inl b)) (.inr q) = true).card
      0 < A ∧ B + 2 * A = 4) ∧
    ∀ p : Fin 19, (univ.filter fun a : Fin 6 => M (.inl a) (.inl p) = true) = D p

/-- The second inner layout has one heavy-line intersection among its retained exterior points. -/
def H2 : Prop :=
  let R := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
  let D (p : Fin 19) :=
    (([[0, 1, 2, 3], [0, 4], [0, 5], [1, 4], [1, 5], [2, 4], [2, 5], [3, 4], [3, 5],
       [0], [0], [1], [1], [2], [2], [3], [3], [4], [5]] : List (List (Fin 6)))[p.val]!).toFinset
  ¬ ∃ (k : ℕ) (M : R → (Fin 19 ⊕ Fin k) → Bool),
    k ≤ 36 ∧
    (∀ l, (univ.filter fun p => M l p = true).card ≤ 11) ∧
    (∀ p, (univ.filter fun l => M l p = true).card = 11) ∧
    (∀ l m p q, l ≠ m → M l p = true → M m p = true →
      M l q = true → M m q = true → p = q) ∧
    (∀ a : Fin 6, ∀ l, Sum.inl a ≠ l →
      ∃! p, M (.inl a) p = true ∧ M l p = true) ∧
    (∀ p q, p ≠ q → ∃! l, M l p = true ∧ M l q = true) ∧
    (∀ a : Fin 6, (univ.filter fun q : Fin k => M (.inl a) (.inr q) = true).card = 6) ∧
    (∀ b : Fin 37, (univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true).card = 3) ∧
    (∀ c : Fin 68, (univ.filter fun p : Fin 19 => M (.inr (.inr c)) (.inl p) = true).card = 1) ∧
    (∀ p : Fin 19, (univ.filter fun b : Fin 37 => M (.inr (.inl b)) (.inl p) = true).card +
      2 * (D p).card = 9) ∧
    (∀ q : Fin k,
      let A := (univ.filter fun a : Fin 6 => M (.inl a) (.inr q) = true).card
      let B := (univ.filter fun b : Fin 37 => M (.inr (.inl b)) (.inr q) = true).card
      0 < A ∧ B + 2 * A = 4) ∧
    ∀ p : Fin 19, (univ.filter fun a : Fin 6 => M (.inl a) (.inl p) = true) = D p

section

variable {R : Type} [Fintype R]

private theorem restrictHeavyColumns
    (heavy : Fin 6 ↪ R) (M : R → (Fin 19 ⊕ Fin 92) → Bool)
    (rows : ∀ l, (univ.filter fun p => M l p = true).card = 11)
    (cols : ∀ p, (univ.filter fun l => M l p = true).card = 11)
    (rowPairs : ∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true)
    (colPairs : ∀ p q, p ≠ q → ∃! l, M l p = true ∧ M l q = true)
    (five : ∀ a, (univ.filter fun p : Fin 19 => M (heavy a) (.inl p) = true).card = 5) :
    ∃ (k : ℕ) (N : R → (Fin 19 ⊕ Fin k) → Bool) (e : Fin k ↪ Fin 92),
      k ≤ 36 ∧
      (∀ l, (univ.filter fun p => N l p = true).card ≤ 11) ∧
      (∀ p, (univ.filter fun l => N l p = true).card = 11) ∧
      (∀ l m p q, l ≠ m → N l p = true → N m p = true →
        N l q = true → N m q = true → p = q) ∧
      (∀ a l, heavy a ≠ l → ∃! p, N (heavy a) p = true ∧ N l p = true) ∧
      (∀ p q, p ≠ q → ∃! l, N l p = true ∧ N l q = true) ∧
      (∀ a, (univ.filter fun q : Fin k => N (heavy a) (.inr q) = true).card = 6) ∧
      (∀ q, ∃ a, N (heavy a) (.inr q) = true) ∧
      (∀ l p, N l (.inl p) = M l (.inl p)) ∧
      ∀ l q, N l (.inr q) = M l (.inr (e q)) := by
  classical
  let E (a : Fin 6) := (univ : Finset (Fin 92)).filter fun q => M (heavy a) (.inr q) = true
  have hE (a : Fin 6) : (E a).card = 6 := by
    have split :
        (univ.filter fun p => M (heavy a) p = true) =
          ((univ : Finset (Fin 19)).filter fun p => M (heavy a) (.inl p) = true).disjSum (E a) := by
      ext p
      cases p <;> simp [E]
    have size := rows (heavy a)
    rw [split, card_disjSum, five a] at size
    omega
  let S := univ.biUnion E
  let k := S.card
  let equiv : Fin k ≃ ↥S := (Finset.equivFin S).symm
  let e : Fin k ↪ Fin 92 := ⟨fun q => (equiv q).val, Subtype.val_injective.comp equiv.injective⟩
  let j := (Function.Embedding.refl (Fin 19)).sumMap e
  let N (l : R) (p : Fin 19 ⊕ Fin k) := M l (j p)
  have cover (a : Fin 6) (q : Fin 92) (hq : M (heavy a) (.inr q) = true) :
      ∃ q', e q' = q := by
    have hS : q ∈ S := mem_biUnion.mpr ⟨a, mem_univ _, mem_filter.mpr ⟨mem_univ _, hq⟩⟩
    exact ⟨equiv.symm ⟨q, hS⟩, congrArg Subtype.val (equiv.apply_symm_apply ⟨q, hS⟩)⟩
  refine ⟨k, N, e, ?_, ?_, fun p => cols (j p), ?_, ?_,
    fun p q ne => colPairs (j p) (j q) (fun h => ne (j.injective h)), ?_, ?_,
    fun _ _ => rfl, fun _ _ => rfl⟩
  · exact (card_biUnion_le_card_mul univ E 6 (fun a _ => (hE a).le)).trans (by decide)
  · intro l
    rw [← rows l]
    exact card_le_card_of_injOn j
      (fun p hp => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2⟩) j.injective.injOn
  · intro l m p q ne hp hm hq hn
    obtain ⟨_, _, unique⟩ := rowPairs l m ne
    apply j.injective
    exact (unique (j p) ⟨hp, hm⟩).trans (unique (j q) ⟨hq, hn⟩).symm
  · intro a l ne
    obtain ⟨p, hp, unique⟩ := rowPairs (heavy a) l ne
    have lift : ∃ p', j p' = p := by
      cases p with
      | inl x => exact ⟨.inl x, rfl⟩
      | inr q =>
        obtain ⟨q', hq'⟩ := cover a q hp.1
        exact ⟨.inr q', congrArg Sum.inr hq'⟩
    obtain ⟨p', hp'⟩ := lift
    exact ⟨p', by simpa only [N, hp'] using hp,
      fun q hq => j.injective ((unique (j q) hq).trans hp'.symm)⟩
  · intro a
    have mapped :
        (univ.filter fun q : Fin k => N (heavy a) (.inr q) = true).map e = E a := by
      ext q
      constructor
      · intro hq
        obtain ⟨q', hq', rfl⟩ := mem_map.mp hq
        exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hq').2⟩
      · intro hq
        obtain ⟨q', eq⟩ := cover a q (mem_filter.mp hq).2
        refine mem_map.mpr ⟨q', mem_filter.mpr ⟨mem_univ _, ?_⟩, eq⟩
        change M (heavy a) (.inr (e q')) = true
        rw [eq]
        exact (mem_filter.mp hq).2
    have size := hE a
    rw [← mapped, card_map] at size
    exact size
  · intro q
    obtain ⟨a, _, ha⟩ := mem_biUnion.mp (equiv q).property
    exact ⟨a, (mem_filter.mp ha).2⟩

end

theorem main : H1 → H2 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro noFirst noSecond
  unfold OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H2_R1.H2
  dsimp only
  rintro ⟨i, M, rows, cols, rowPairs, colPairs, five, three, one, inside, outside, support⟩
  obtain ⟨k, N, e, hk, hRows, hCols, hAtMost, hHeavyMeet, hColPairs, hHeavyDegree,
    hPositive, hIn, hOut⟩ := restrictHeavyColumns Function.Embedding.inl M rows cols rowPairs colPairs five
  have hThree (b : Fin 37) :
      (univ.filter fun p : Fin 19 => N (.inr (.inl b)) (.inl p) = true).card = 3 := by
    simpa only [hIn] using three b
  have hOne (c : Fin 68) :
      (univ.filter fun p : Fin 19 => N (.inr (.inr c)) (.inl p) = true).card = 1 := by
    simpa only [hIn] using one c
  have hOutside (q : Fin k) :
      let A := (univ.filter fun a : Fin 6 => N (.inl a) (.inr q) = true).card
      let B := (univ.filter fun b : Fin 37 => N (.inr (.inl b)) (.inr q) = true).card
      0 < A ∧ B + 2 * A = 4 := by
    obtain ⟨a, ha⟩ := hPositive q
    exact ⟨card_pos.mpr ⟨a, mem_filter.mpr ⟨mem_univ _, ha⟩⟩,
      by simpa only [hOut] using outside (e q)⟩
  have hInside (p : Fin 19) :
      (univ.filter fun b : Fin 37 => N (.inr (.inl b)) (.inl p) = true).card +
        2 * (univ.filter fun a : Fin 6 => M (.inl a) (.inl p) = true).card = 9 := by
    simpa only [hIn] using inside p
  fin_cases i
  · apply noFirst
    refine ⟨k, N, hk, hRows, hCols, hAtMost, hHeavyMeet, hColPairs, hHeavyDegree, hThree,
      hOne, ?_, hOutside, ?_⟩
    · intro p
      simpa [support p] using hInside p
    · intro p
      simpa [hIn] using support p
  · apply noSecond
    refine ⟨k, N, hk, hRows, hCols, hAtMost, hHeavyMeet, hColPairs, hHeavyDegree, hThree,
      hOne, ?_, hOutside, ?_⟩
    · intro p
      simpa [support p] using hInside p
    · intro p
      simpa [hIn] using support p

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H2_R1_H2_R2
