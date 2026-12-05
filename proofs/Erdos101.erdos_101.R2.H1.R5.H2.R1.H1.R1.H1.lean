import OMAReductions.R_Erdos101_erdos_101_R2_H1_R5_H2_R1_H1_R1
import Mathlib

-- Step Erdos101.erdos_101.R2.H1.R5.H2.R1.H1.R1.H1: peeling a family E of at least delta n ^ 2 triples
-- so that every coordinate value that occurs in the result is shared by at least delta n / 6
-- members, keeping at least delta n ^ 2 / 2 of them. With theta = delta n / 6, among the sets X of
-- pairs (coordinate, value) whose removal keeps at least |E| - theta |X| triples, take one of
-- largest size. There are only 3 n pairs, so at least |E| - theta 3 n >= delta n ^ 2 / 2 triples
-- remain, and a coordinate class of size below theta in the result would let X grow.

namespace OMAStepE101Peel3

open Finset
open scoped Classical

/-- The elements of `E` whose `f k` values avoid all pairs `(k, v)` of `X`. -/
noncomputable def keep {T V ι : Type*} (f : ι → T → V) (E : Finset T) (X : Finset (ι × V)) :
    Finset T :=
  E.filter (fun t => ∀ kv ∈ X, f kv.1 t ≠ kv.2)

/-- Peeling when only the pairs of `Y` can occur. -/
theorem peelY {T V ι : Type*} (f : ι → T → V) (θ : ℝ) (hθ : 0 ≤ θ) (E : Finset T)
    (Y : Finset (ι × V)) (hY : ∀ e ∈ E, ∀ k, (k, f k e) ∈ Y) :
    ∃ U ⊆ E, (E.card : ℝ) - θ * Y.card ≤ U.card ∧
      ∀ e ∈ U, ∀ k, θ ≤ ((U.filter (fun t => f k t = f k e)).card : ℝ) := by
  have h0 : (∅ : Finset (ι × V)) ∈ Y.powerset.filter
      (fun X => (E.card : ℝ) - θ * X.card ≤ (keep f E X).card) := by
    rw [mem_filter]
    refine ⟨empty_mem_powerset _, ?_⟩
    have hk : keep f E ∅ = E := by
      unfold keep
      exact filter_true_of_mem (fun t _ kv hkv => absurd hkv (notMem_empty kv))
    rw [hk, card_empty, Nat.cast_zero, mul_zero, sub_zero]
  obtain ⟨X, hXG, hmax⟩ := exists_max_image (Y.powerset.filter
      (fun X => (E.card : ℝ) - θ * X.card ≤ (keep f E X).card)) card ⟨∅, h0⟩
  obtain ⟨hXY, hXgood⟩ := mem_filter.mp hXG
  rw [mem_powerset] at hXY
  refine ⟨keep f E X, filter_subset _ _, ?_, ?_⟩
  · have hXc : (X.card : ℝ) ≤ Y.card := by exact_mod_cast card_le_card hXY
    have := mul_le_mul_of_nonneg_left hXc hθ
    linarith
  · intro e he k
    by_contra hlt
    push_neg at hlt
    have heE : e ∈ E := (mem_filter.mp he).1
    have hkX : (k, f k e) ∉ X := by
      intro h
      exact (mem_filter.mp he).2 (k, f k e) h rfl
    have hins : keep f E (insert (k, f k e) X) =
        (keep f E X).filter (fun t => ¬ f k t = f k e) := by
      unfold keep
      ext t
      simp only [mem_filter, mem_insert, forall_eq_or_imp, ne_eq]
      tauto
    have hsplit := card_filter_add_card_filter_not (s := keep f E X) (fun t => f k t = f k e)
    have hsplitR : (((keep f E X).filter (fun t => f k t = f k e)).card : ℝ) +
        ((keep f E X).filter (fun t => ¬ f k t = f k e)).card = (keep f E X).card := by
      exact_mod_cast hsplit
    have hgood' : insert (k, f k e) X ∈ Y.powerset.filter
        (fun X => (E.card : ℝ) - θ * X.card ≤ (keep f E X).card) := by
      rw [mem_filter, mem_powerset]
      refine ⟨insert_subset (hY e heE k) hXY, ?_⟩
      rw [hins, card_insert_of_notMem hkX]
      push_cast
      linarith
    have hle := hmax _ hgood'
    rw [card_insert_of_notMem hkX] at hle
    omega

end OMAStepE101Peel3

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R5_H2_R1_H1_R1.H1 := by
  intro V _ _ E δ hδ hE
  have hθ : 0 ≤ (δ / 6) * (Fintype.card V : ℝ) := by positivity
  obtain ⟨U, hUE, hUcard, hUf⟩ := OMAStepE101Peel3.peelY
    (![Prod.fst, fun t => t.2.1, fun t => t.2.2] : Fin 3 → (V × V × V) → V)
    ((δ / 6) * Fintype.card V) hθ E ((Finset.univ : Finset (Fin 3)) ×ˢ (Finset.univ : Finset V))
    (fun _ _ _ => Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩)
  have hY : (((Finset.univ : Finset (Fin 3)) ×ˢ (Finset.univ : Finset V)).card : ℝ) =
      3 * Fintype.card V := by
    rw [Finset.card_product, Finset.card_univ, Finset.card_univ, Fintype.card_fin]
    push_cast
    ring
  rw [hY] at hUcard
  refine ⟨U, hUE, by nlinarith, ?_⟩
  intro p hp e he
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl
  · simpa [Finset.filter_congr_decidable] using hUf e he 0
  · simpa [Finset.filter_congr_decidable] using hUf e he 1
  · simpa [Finset.filter_congr_decidable] using hUf e he 2
