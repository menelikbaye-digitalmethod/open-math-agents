import OMAReductions.R_Erdos101_erdos_101_R10_H2_R3_H2_R2_H2_R2

open Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R10_H2_R3_H2_R2_H2_R2.H2 := by
  intro δ hδ
  refine ⟨δ ^ 4, by positivity, ?_⟩
  intro U E hE hEc
  obtain ⟨deg, hdeg⟩ : ∃ deg : (Fin 3 → ℝ) → ℕ,
      ∀ a, deg a = (U.filter (fun b => (a, b) ∈ E)).card := ⟨_, fun _ => rfl⟩
  obtain ⟨cod, hcod⟩ : ∃ cod : (Fin 3 → ℝ) × (Fin 3 → ℝ) → ℕ,
      ∀ b, cod b = (U.filter (fun a => (a, b.1) ∈ E ∧ (a, b.2) ∈ E)).card := ⟨_, fun _ => rfl⟩
  have hcount : (((U ×ˢ U) ×ˢ (U ×ˢ U)).filter (fun q =>
        (q.1.1, q.2.1) ∈ E ∧ (q.1.1, q.2.2) ∈ E ∧
        (q.1.2, q.2.1) ∈ E ∧ (q.1.2, q.2.2) ∈ E)).card = ∑ b ∈ U ×ˢ U, cod b ^ 2 := by
    rw [card_filter, sum_product_right]
    refine sum_congr rfl (fun b _ => ?_)
    rw [← card_filter]
    have : (U ×ˢ U).filter (fun a : (Fin 3 → ℝ) × (Fin 3 → ℝ) => (a.1, b.1) ∈ E ∧ (a.1, b.2) ∈ E ∧
        (a.2, b.1) ∈ E ∧ (a.2, b.2) ∈ E)
        = (U.filter (fun a => (a, b.1) ∈ E ∧ (a, b.2) ∈ E)) ×ˢ
          (U.filter (fun a => (a, b.1) ∈ E ∧ (a, b.2) ∈ E)) := by
      ext x; simp only [mem_filter, mem_product]; tauto
    rw [this, card_product, hcod, sq]
  have hcodsum : ∑ b ∈ U ×ˢ U, cod b = ∑ a ∈ U, deg a ^ 2 := by
    simp only [hcod, card_filter]
    rw [sum_comm]
    refine sum_congr rfl (fun a _ => ?_)
    rw [← card_filter]
    have : (U ×ˢ U).filter (fun b : (Fin 3 → ℝ) × (Fin 3 → ℝ) => (a, b.1) ∈ E ∧ (a, b.2) ∈ E)
        = (U.filter (fun b => (a, b) ∈ E)) ×ˢ (U.filter (fun b => (a, b) ∈ E)) := by
      ext x; simp only [mem_filter, mem_product]; tauto
    rw [this, card_product, hdeg, sq]
  have hdegsum : E.card = ∑ a ∈ U, deg a := by
    have hE' : E = (U ×ˢ U).filter (fun z => z ∈ E) := by
      ext z; simp only [mem_filter]; exact ⟨fun h => ⟨hE h, h⟩, fun h => h.2⟩
    rw [hE', card_filter, sum_product]
    refine sum_congr rfl (fun a _ => ?_)
    rw [hdeg, card_filter]
  rw [hcount]
  push_cast
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = (U.card : ℝ) := ⟨_, rfl⟩
  rw [← hm] at hEc ⊢
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∑ a ∈ U, (deg a : ℝ) ^ 2 := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = ∑ b ∈ U ×ˢ U, (cod b : ℝ) ^ 2 := ⟨_, rfl⟩
  rw [← hQ]
  have hCS1 : (E.card : ℝ) ^ 2 ≤ m * S := by
    have h := sq_sum_le_card_mul_sum_sq (s := U) (f := fun a => (deg a : ℝ))
    rw [hdegsum, hm, hS]; push_cast; exact h
  have hCS2 : S ^ 2 ≤ m ^ 2 * Q := by
    have h := sq_sum_le_card_mul_sum_sq (s := U ×ˢ U) (f := fun b => (cod b : ℝ))
    have h2 : (∑ b ∈ U ×ˢ U, (cod b : ℝ)) = S := by rw [hS]; exact_mod_cast hcodsum
    rw [h2, card_product] at h
    rw [hm, hQ]; push_cast at h ⊢; nlinarith [h]
  have hm0 : 0 ≤ m := by rw [hm]; positivity
  rcases hm0.eq_or_lt with h0 | hpos
  · rw [← h0]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    rw [hQ]; positivity
  · have hE2 : (δ * m ^ 2) ^ 2 ≤ (E.card : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hEc 2
    have h1 : m * (δ ^ 2 * m ^ 3) ≤ m * S := by nlinarith
    have h1' : δ ^ 2 * m ^ 3 ≤ S := le_of_mul_le_mul_left h1 hpos
    have h2 : (δ ^ 2 * m ^ 3) ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ (by positivity) h1' 2
    have h3 : m ^ 2 * (δ ^ 4 * m ^ 4) ≤ m ^ 2 * Q := by nlinarith
    exact le_of_mul_le_mul_left h3 (by positivity)
