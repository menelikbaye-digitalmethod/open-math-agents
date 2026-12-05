import OMAStatements.S_mo_404602
import Mathlib

open OMA.S_mo_404602

private lemma parity_eq_of_orth (u v : Fin 4 → ℤ)
    (hu : ∀ j, u j = 1 ∨ u j = -1) (hv : ∀ j, v j = 1 ∨ v j = -1)
    (hu0 : u 0 = 1) (hv0 : v 0 = 1)
    (horth : ∑ k : Fin 4, u k * v k = 0) :
    u 1 * u 2 * u 3 = v 1 * v 2 * v 3 := by
  rw [Fin.sum_univ_four, hu0, hv0] at horth
  rcases hu 1 with h1 | h1 <;> rcases hu 2 with h2 | h2 <;> rcases hu 3 with h3 | h3 <;>
  rcases hv 1 with g1 | g1 <;> rcases hv 2 with g2 | g2 <;> rcases hv 3 with g3 | g3 <;>
  simp only [h1, h2, h3, g1, g2, g3] at horth ⊢ <;> omega

private lemma mem_rows1_of_prod_one (u : Fin 4 → ℤ)
    (hu : ∀ j, u j = 1 ∨ u j = -1) (hu0 : u 0 = 1) (hp : u 1 * u 2 * u 3 = 1) :
    u ∈ rows₁ := by
  have heq : u = ![u 0, u 1, u 2, u 3] := by
    funext j; fin_cases j <;> rfl
  rw [heq, hu0]
  rcases hu 1 with h1 | h1 <;> rcases hu 2 with h2 | h2 <;> rcases hu 3 with h3 | h3 <;>
  simp only [h1, h2, h3] at hp ⊢
  all_goals first | omega | (unfold rows₁; simp)

private lemma mem_rows2_of_prod_neg_one (u : Fin 4 → ℤ)
    (hu : ∀ j, u j = 1 ∨ u j = -1) (hu0 : u 0 = 1) (hp : u 1 * u 2 * u 3 = -1) :
    u ∈ rows₂ := by
  have heq : u = ![u 0, u 1, u 2, u 3] := by
    funext j; fin_cases j <;> rfl
  rw [heq, hu0]
  rcases hu 1 with h1 | h1 <;> rcases hu 2 with h2 | h2 <;> rcases hu 3 with h3 | h3 <;>
  simp only [h1, h2, h3] at hp ⊢
  all_goals first | omega | (unfold rows₂; simp)

theorem OMA.solution : type_of% @OMA.S_mo_404602.main := by
  intro X hpm hcol0 horth
  have hinj : Function.Injective X := by
    intro i j hij
    by_contra hne
    have h0 := horth i j hne
    rw [hij] at h0
    have h4 : ∑ k : Fin 4, X j k * X j k = 4 := by
      have h1 : ∀ k : Fin 4, X j k * X j k = 1 := fun k => by
        rcases hpm j k with h | h <;> simp [h]
      simp [h1]
    omega
  have hcard_img : (Finset.univ.image X).card = 4 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hcard1 : rows₁.card = 4 := by decide
  have hcard2 : rows₂.card = 4 := by decide
  have hp0 : X 0 1 * X 0 2 * X 0 3 = 1 ∨ X 0 1 * X 0 2 * X 0 3 = -1 := by
    rcases hpm 0 1 with h1 | h1 <;> rcases hpm 0 2 with h2 | h2 <;> rcases hpm 0 3 with h3 | h3 <;>
    simp [h1, h2, h3]
  have hsame : ∀ i : Fin 4, X i 1 * X i 2 * X i 3 = X 0 1 * X 0 2 * X 0 3 := by
    intro i
    by_cases hi : i = 0
    · subst hi; rfl
    · exact parity_eq_of_orth (X i) (X 0) (hpm i) (hpm 0) (hcol0 i) (hcol0 0) (horth i 0 hi)
  rcases hp0 with hp | hp
  · left
    apply Finset.eq_of_subset_of_card_le
    · intro r hr
      rcases Finset.mem_image.mp hr with ⟨i, _, rfl⟩
      exact mem_rows1_of_prod_one (X i) (hpm i) (hcol0 i) ((hsame i).trans hp)
    · omega
  · right
    apply Finset.eq_of_subset_of_card_le
    · intro r hr
      rcases Finset.mem_image.mp hr with ⟨i, _, rfl⟩
      exact mem_rows2_of_prod_neg_one (X i) (hpm i) (hcol0 i) ((hsame i).trans hp)
    · omega
