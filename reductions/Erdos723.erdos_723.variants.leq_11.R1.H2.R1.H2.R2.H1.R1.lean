import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H2_R2

-- Fix vertex 0 in the twelve-point matching model of an abstract hyperoval.
-- The K10 factorization perspective was recorded by @jfleddy49 in the parent
-- problem notes on 2026-11-30 at 04:20 UTC.
namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H2_R2_H1_R1

def H1 : Prop :=
  ∀ F : Fin 99 → Finset (Finset (Fin 12)),
    (∀ t e, e ∈ F t → e.card = 2) →
    (∀ t i, ∃! e, e ∈ F t ∧ i ∈ e) →
    (∀ e f : Finset (Fin 12), e.card = 2 → f.card = 2 → Disjoint e f →
      ∃! t, e ∈ F t ∧ f ∈ F t) →
    ∃ (mate : Fin 99 → Fin 12) (R : Fin 99 → Finset (Finset (Fin 12))),
      ((∀ t, mate t ≠ 0) ∧
      (∀ t e, e ∈ R t → e.card = 2 ∧ 0 ∉ e ∧ mate t ∉ e) ∧
      (∀ t i, i ≠ 0 → i ≠ mate t → ∃! e, e ∈ R t ∧ i ∈ e) ∧
      (∀ j, j ≠ 0 → ∀ e : Finset (Fin 12), e.card = 2 → 0 ∉ e → j ∉ e →
        ∃! t, mate t = j ∧ e ∈ R t) ∧
      (∀ e f : Finset (Fin 12), e.card = 2 → f.card = 2 → 0 ∉ e → 0 ∉ f → Disjoint e f →
        ∃! t, e ∈ R t ∧ f ∈ R t)) ∧
      (∀ j : Fin 12, j ≠ 0 → (Finset.univ.filter (fun t => mate t = j)).card = 9)

def H2 : Prop := ¬ ∃ (mate : Fin 99 → Fin 12) (R : Fin 99 → Finset (Finset (Fin 12))),
      ((∀ t, mate t ≠ 0) ∧
      (∀ t e, e ∈ R t → e.card = 2 ∧ 0 ∉ e ∧ mate t ∉ e) ∧
      (∀ t i, i ≠ 0 → i ≠ mate t → ∃! e, e ∈ R t ∧ i ∈ e) ∧
      (∀ j, j ≠ 0 → ∀ e : Finset (Fin 12), e.card = 2 → 0 ∉ e → j ∉ e →
        ∃! t, mate t = j ∧ e ∈ R t) ∧
      (∀ e f : Finset (Fin 12), e.card = 2 → f.card = 2 → 0 ∉ e → 0 ∉ f → Disjoint e f →
        ∃! t, e ∈ R t ∧ f ∈ R t)) ∧
      (∀ j : Fin 12, j ≠ 0 → (Finset.univ.filter (fun t => mate t = j)).card = 9)

theorem main : H1 → H2 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H2_R2.H1 := by
  rintro extract exclude ⟨F, edges, cover, pairs⟩
  exact exclude (extract F edges cover pairs)

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H2_R2_H1_R1
