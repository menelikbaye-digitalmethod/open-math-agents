import OMAReductions.R_Erdos101_erdos_101_R4_H2_R5
import Mathlib

open Finset EuclideanGeometry
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R4_H2_R5.H1 := fun η hη => by
  refine ⟨⌈3 / η ^ 4⌉₊ + 1, fun n X Y E hN hX hY hE hEc => ?_⟩
  let A : ℝ² × ℝ² → ℝ² → Prop := fun yp x => (x, yp.1) ∈ E ∧ (x, yp.2) ∈ E
  let c : ℝ² × ℝ² → ℕ := fun yp => (X.filter (A yp)).card
  let d : ℝ² → ℕ := fun x => (Y.filter fun y => (x, y) ∈ E).card
  let P : (ℝ² × ℝ²) × (ℝ² × ℝ²) → Prop := fun pq => A pq.2 pq.1.1 ∧ A pq.2 pq.1.2
  let Fu := ((X ×ˢ X) ×ˢ (Y ×ˢ Y)).filter P
  have hFu : Fu.card = ∑ yp ∈ Y ×ˢ Y, c yp ^ 2 := by
    rw [card_filter, sum_product, sum_comm]
    refine sum_congr rfl fun yp _ => ?_
    rw [← card_filter, show ((X ×ˢ X).filter fun x => P (x, yp)) = X.filter (A yp) ×ˢ X.filter (A yp) by
      ext ⟨x1, x2⟩; simp only [mem_filter, mem_product, P]; tauto, card_product, sq]
  have hS1 : ∑ yp ∈ Y ×ˢ Y, c yp = ∑ x ∈ X, d x ^ 2 := by
    simp_rw [c, card_filter]; rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [← card_filter, show ((Y ×ˢ Y).filter fun yp => A yp x) = (Y.filter fun y => (x, y) ∈ E) ×ˢ (Y.filter fun y => (x, y) ∈ E) by
      ext ⟨y1, y2⟩; simp only [mem_filter, mem_product, A]; tauto, card_product, sq]
  have hE1 : ∑ x ∈ X, d x = E.card := by
    simp_rw [d, card_filter]; rw [← sum_product', ← card_filter]
    congr 1; ext p; simp only [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hE h, h⟩⟩
  set T := (X.offDiag ×ˢ Y.offDiag).filter fun pq =>
    (pq.1.1, pq.2.1) ∈ E ∧ (pq.1.1, pq.2.2) ∈ E ∧ (pq.1.2, pq.2.1) ∈ E ∧ (pq.1.2, pq.2.2) ∈ E
  have hgood : Fu.filter (fun pq => pq.1.1 ≠ pq.1.2 ∧ pq.2.1 ≠ pq.2.2) = T := by
    ext ⟨⟨x1, x2⟩, ⟨y1, y2⟩⟩; simp only [Fu, P, A, T, mem_filter, mem_product, mem_offDiag]; tauto
  have hbad : Fu.filter (fun pq => ¬ (pq.1.1 ≠ pq.1.2 ∧ pq.2.1 ≠ pq.2.2)) ⊆
      Fu.filter (fun pq => pq.1.1 = pq.1.2) ∪ Fu.filter (fun pq => pq.2.1 = pq.2.2) := fun pq hpq => by
    obtain ⟨h1, h2⟩ := mem_filter.mp hpq; simp only [mem_union, mem_filter]; tauto
  have hd1 : (Fu.filter fun pq => pq.1.1 = pq.1.2).card ≤ n * (n * n) :=
    calc _ ≤ (X ×ˢ (Y ×ˢ Y)).card := card_le_card_of_injOn (fun pq => (pq.1.1, pq.2))
          (fun pq hpq => by
            have h1 := (mem_filter.mp (mem_filter.mp hpq).1).1; simp only [mem_product] at h1
            exact mem_product.mpr ⟨h1.1.1, mem_product.mpr h1.2⟩)
          (fun ⟨⟨_, _⟩, _⟩ ha ⟨⟨_, _⟩, _⟩ hb hab => by
            simp only [coe_filter, Set.mem_setOf_eq, Prod.mk.injEq] at ha hb hab
            obtain ⟨rfl, rfl⟩ := hab; rw [← ha.2, ← hb.2])
      _ = X.card * (Y.card * Y.card) := by simp [card_product]
      _ ≤ n * (n * n) := Nat.mul_le_mul hX (Nat.mul_le_mul hY hY)
  have hd2 : (Fu.filter fun pq => pq.2.1 = pq.2.2).card ≤ n * (n * n) :=
    calc _ ≤ ((X ×ˢ X) ×ˢ Y).card := card_le_card_of_injOn (fun pq => (pq.1, pq.2.1))
          (fun pq hpq => by
            have h1 := (mem_filter.mp (mem_filter.mp hpq).1).1; simp only [mem_product] at h1
            exact mem_product.mpr ⟨mem_product.mpr h1.1, h1.2.1⟩)
          (fun ⟨_, ⟨_, _⟩⟩ ha ⟨_, ⟨_, _⟩⟩ hb hab => by
            simp only [coe_filter, Set.mem_setOf_eq, Prod.mk.injEq] at ha hb hab
            obtain ⟨rfl, rfl⟩ := hab; rw [← ha.2, ← hb.2])
      _ = X.card * X.card * Y.card := by simp [card_product]
      _ ≤ n * (n * n) := by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul (Nat.mul_le_mul hX hX) hY
  have hFuT : Fu.card ≤ T.card + 2 * n ^ 3 := by
    have hsplit := card_filter_add_card_filter_not (s := Fu) (p := fun pq => pq.1.1 ≠ pq.1.2 ∧ pq.2.1 ≠ pq.2.2)
    rw [hgood] at hsplit
    have := (card_le_card hbad).trans (card_union_le _ _)
    have : n * (n * n) = n ^ 3 := by ring
    omega
  have hCS1 : E.card ^ 2 ≤ X.card * ∑ yp ∈ Y ×ˢ Y, c yp := by rw [← hE1, hS1]; exact sq_sum_le_card_mul_sum_sq
  have hCS2 : (∑ yp ∈ Y ×ˢ Y, c yp) ^ 2 ≤ Y.card ^ 2 * Fu.card := by
    have h := sq_sum_le_card_mul_sum_sq (s := Y ×ˢ Y) (f := c)
    rw [← hFu, card_product, ← sq] at h; exact h
  set S1 := ∑ yp ∈ Y ×ˢ Y, c yp
  have hnR : (3 / η ^ 4 : ℝ) < n := by
    have : ((⌈3 / η ^ 4⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hN
    push_cast at this; linarith [Nat.le_ceil (3 / η ^ 4)]
  have hnpos : (0 : ℝ) < n := lt_trans (by positivity) hnR
  have h3 : 3 ≤ η ^ 4 * n := by rw [div_lt_iff₀ (by positivity)] at hnR; linarith
  have rCS1 : (E.card : ℝ) ^ 2 ≤ n * S1 := by
    have : (E.card : ℝ) ^ 2 ≤ X.card * S1 := by exact_mod_cast hCS1
    nlinarith [show (X.card : ℝ) ≤ n by exact_mod_cast hX, show (0 : ℝ) ≤ S1 from Nat.cast_nonneg _]
  have rCS2 : (S1 : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 * Fu.card := by
    have : (S1 : ℝ) ^ 2 ≤ (Y.card : ℝ) ^ 2 * Fu.card := by exact_mod_cast hCS2
    have : (Y.card : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by nlinarith [show (Y.card : ℝ) ≤ n by exact_mod_cast hY, show (0 : ℝ) ≤ Y.card from Nat.cast_nonneg _]
    nlinarith [show (0 : ℝ) ≤ (Fu.card : ℝ) from Nat.cast_nonneg _]
  have hS1low : η ^ 2 * (n : ℝ) ^ 3 ≤ S1 := le_of_mul_le_mul_left (by nlinarith [pow_le_pow_left₀ (by positivity) hEc 2]) hnpos
  have hQlow : η ^ 4 * (n : ℝ) ^ 4 ≤ Fu.card := le_of_mul_le_mul_left (by nlinarith [pow_le_pow_left₀ (by positivity) hS1low 2]) (by positivity : (0 : ℝ) < n ^ 2)
  have hQT : (Fu.card : ℝ) ≤ T.card + 2 * (n : ℝ) ^ 3 := by exact_mod_cast hFuT
  nlinarith [mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ n ^ 3)]
