import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1

/-! Restrict the extension search to the six long and thirty-seven medium rows. -/

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1

open Finset

def H1 : Prop :=
  let Rows := Fin 6 ⊕ Fin 37
  let Points := Fin 19 ⊕ Fin 92
  let layout : Fin 19 → Finset (Fin 6) := fun p =>
    (([[0, 1], [0, 2], [1, 2], [0, 3], [1, 3], [0, 4], [2, 4], [1, 5], [2, 3, 5], [4, 5], [0], [1], [2], [3], [3], [4], [4], [5], [5]] : List (List (Fin 6)))[p.val]!).toFinset
  ¬ ∃ M : Rows → Points → Bool,
    (∀ r, (univ.filter fun p => M r p = true).card = 11) ∧
    (∀ r s, r ≠ s → ∀ p q,
      M r p = true → M s p = true →
      M r q = true → M s q = true → p = q) ∧
    (∀ b : Fin 37,
      (univ.filter fun p : Fin 19 => M (.inr b) (.inl p) = true).card = 3) ∧
    (∀ p : Fin 19,
      (univ.filter fun b : Fin 37 => M (.inr b) (.inl p) = true).card +
      2 * (univ.filter fun a : Fin 6 => M (.inl a) (.inl p) = true).card = 9) ∧
    (∀ p : Fin 92,
      (univ.filter fun b : Fin 37 => M (.inr b) (.inr p) = true).card +
      2 * (univ.filter fun a : Fin 6 => M (.inl a) (.inr p) = true).card = 4) ∧
    (∀ p : Fin 19,
      (univ.filter fun a : Fin 6 => M (.inl a) (.inl p) = true) = layout p) ∧
    ∃ b : Fin 37,
      M (.inr b) (.inl (3 : Fin 19)) = true ∧
      M (.inr b) (.inl (6 : Fin 19)) = true ∧
      M (.inr b) (.inl (7 : Fin 19)) = true

def H2 : Prop :=
  ∀ N : (Fin 6 ⊕ (Fin 37 ⊕ Fin 68)) → (Fin 19 ⊕ Fin 92) → Bool,
    (∀ r s, r ≠ s → ∃! p, N r p = true ∧ N s p = true) →
    let embed : (Fin 6 ⊕ Fin 37) → (Fin 6 ⊕ (Fin 37 ⊕ Fin 68)) :=
      Sum.elim Sum.inl (fun b => Sum.inr (Sum.inl b))
    ∀ r s : Fin 6 ⊕ Fin 37, r ≠ s →
      ∀ p q, N (embed r) p = true → N (embed s) p = true →
      N (embed r) q = true → N (embed s) q = true → p = q

theorem main : H1 → H2 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1.H1 := by
  intro h1 h2
  rw [OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1.H1]
  rintro ⟨N, hValid, hCols, b, hb⟩
  rcases hValid with ⟨hRows, hPoints, hRR, hPP, hA, hB, hC, hI, hE⟩
  let embed : (Fin 6 ⊕ Fin 37) → (Fin 6 ⊕ (Fin 37 ⊕ Fin 68)) :=
    Sum.elim Sum.inl (fun b => Sum.inr (Sum.inl b))
  let M : (Fin 6 ⊕ Fin 37) → (Fin 19 ⊕ Fin 92) → Bool :=
    fun r p => N (embed r) p
  apply h1
  refine ⟨M, ?_, ?_, hB, hI, hE, hCols, b, hb⟩
  · intro r
    exact hRows (embed r)
  · exact h2 N hRR

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1
