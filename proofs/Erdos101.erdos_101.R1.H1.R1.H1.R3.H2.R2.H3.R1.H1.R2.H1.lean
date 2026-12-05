import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R2_H3_R1_H1_R2
import Mathlib.Algebra.Order.Chebyshev

/-! Ordered grid counts for a bipartite line incidence relation. -/

open scoped Classical
open EuclideanGeometry

namespace OMA.GridCount

lemma count_columns {α β : Type*} (s : Finset α) (t : Finset β) (r : α → β → Prop)
    [∀ x y, Decidable (r x y)] :
    (((s ×ˢ t).filter (fun p => r p.1 p.2)).card : ℝ) =
      ∑ y ∈ t, ((s.filter (fun x => r x y)).card : ℝ) := by
  rw [Finset.natCast_card_filter, Finset.sum_product_right]
  simp

lemma count_rows {α β : Type*} (s : Finset α) (t : Finset β) (r : α → β → Prop)
    [∀ x y, Decidable (r x y)] :
    (((s ×ˢ t).filter (fun p => r p.1 p.2)).card : ℝ) =
      ∑ x ∈ s, ((t.filter (fun y => r x y)).card : ℝ) := by
  rw [Finset.natCast_card_filter, Finset.sum_product]
  simp

lemma double_left {α β : Type*} (s : Finset α) (t : Finset β) (r : α → β → Prop)
    [∀ x y, Decidable (r x y)] :
    (((s ×ˢ t).filter (fun p => r p.1 p.2)).card : ℝ) ^ 2 ≤
      t.card * ((((s ×ˢ s) ×ˢ t).filter (fun z => r z.1.1 z.2 ∧ r z.1.2 z.2)).card : ℝ) := by
  rw [count_columns s t r, count_columns (s ×ˢ s) t (fun p y => r p.1 y ∧ r p.2 y)]
  have hp (y : β) : (s ×ˢ s).filter (fun z => r z.1 y ∧ r z.2 y) =
      s.filter (fun x => r x y) ×ˢ s.filter (fun x => r x y) :=
    Finset.filter_product (fun x => r x y) (fun x => r x y)
  simpa only [hp, Finset.card_product, Nat.cast_mul, sq] using
    (sq_sum_le_card_mul_sum_sq (s := t) (f := fun y => ((s.filter (fun x => r x y)).card : ℝ)))

lemma double_right {α β : Type*} (s : Finset α) (t : Finset β) (r : α → β → Prop)
    [∀ x y, Decidable (r x y)] :
    (((s ×ˢ t).filter (fun p => r p.1 p.2)).card : ℝ) ^ 2 ≤
      s.card * (((s ×ˢ (t ×ˢ t)).filter (fun z => r z.1 z.2.1 ∧ r z.1 z.2.2)).card : ℝ) := by
  rw [count_rows s t r, count_rows s (t ×ˢ t) (fun x p => r x p.1 ∧ r x p.2)]
  simpa only [Finset.filter_product, Finset.card_product, Nat.cast_mul, sq] using
    (sq_sum_le_card_mul_sum_sq (s := s) (f := fun x => ((t.filter (fun y => r x y)).card : ℝ)))

lemma diagonal_loss {α β : Type*} [DecidableEq α] [DecidableEq β] (s : Finset α) (t : Finset β)
    (g : Finset ((α × α) × (β × β))) (hg : g ⊆ (s ×ˢ s) ×ˢ (t ×ˢ t)) :
    g.card ≤ (g.filter (fun z => z.1.1 ≠ z.1.2 ∧ z.2.1 ≠ z.2.2)).card +
      s.card * (t.card * t.card) + (s.card * s.card) * t.card := by
  let k := g.filter (fun z => z.1.1 ≠ z.1.2 ∧ z.2.1 ≠ z.2.2)
  let a := s.diag ×ˢ (t ×ˢ t)
  let b := (s ×ˢ s) ×ˢ t.diag
  have hsub : g ⊆ (k ∪ a) ∪ b := by
    intro z hz
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp (hg hz)
    by_cases h₁ : z.1.1 = z.1.2
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_product.mpr
        ⟨Finset.mem_diag.mpr ⟨(Finset.mem_product.mp hx).1, h₁⟩, hy⟩))
    by_cases h₂ : z.2.1 = z.2.2
    · exact Finset.mem_union_right _ (Finset.mem_product.mpr
        ⟨hx, Finset.mem_diag.mpr ⟨(Finset.mem_product.mp hy).1, h₂⟩⟩)
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz, h₁, h₂⟩))
  calc
    g.card ≤ ((k ∪ a) ∪ b).card := Finset.card_le_card hsub
    _ ≤ (k ∪ a).card + b.card := Finset.card_union_le _ _
    _ ≤ k.card + a.card + b.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ = _ := by simp only [a, b, Finset.card_product, Finset.diag_card, k]

lemma grid_estimate {r n x y e t g k : ℝ}
    (hr : 0 < r) (hn : 0 < n) (hx : 0 ≤ x) (ht : 0 ≤ t) (hg : 0 ≤ g)
    (hlarge : 1 ≤ r ^ 4 * n) (hsmall : 3 * x ≤ n) (hy : y ≤ n)
    (he : r * n ^ 2 ≤ e) (h₁ : e ^ 2 ≤ y * t) (h₂ : t ^ 2 ≤ x ^ 2 * g)
    (hloss : g ≤ k + 2 * n ^ 3) : r ^ 4 * n ^ 4 ≤ k := by
  have htlow : r ^ 2 * n ^ 3 ≤ t := by
    have h : n * (r ^ 2 * n ^ 3) ≤ n * t := calc
      _ = (r * n ^ 2) ^ 2 := by ring
      _ ≤ e ^ 2 := by gcongr
      _ ≤ y * t := h₁
      _ ≤ n * t := mul_le_mul_of_nonneg_right hy ht
    exact le_of_mul_le_mul_left h hn
  have hglow : 9 * (r ^ 4 * n ^ 4) ≤ g := by
    have h : n ^ 2 * (9 * (r ^ 4 * n ^ 4)) ≤ n ^ 2 * g := calc
      _ = 9 * (r ^ 2 * n ^ 3) ^ 2 := by ring
      _ ≤ 9 * t ^ 2 := by gcongr
      _ ≤ 9 * (x ^ 2 * g) := by gcongr
      _ = (3 * x) ^ 2 * g := by ring
      _ ≤ n ^ 2 * g := by gcongr
    exact le_of_mul_le_mul_left h (by positivity)
  have hcost : n ^ 3 ≤ r ^ 4 * n ^ 4 := calc
    _ = 1 * n ^ 3 := by ring
    _ ≤ (r ^ 4 * n) * n ^ 3 := mul_le_mul_of_nonneg_right hlarge (by positivity)
    _ = _ := by ring
  linarith [show 0 ≤ n ^ 3 by positivity]

end OMA.GridCount

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R2_H3_R1_H1_R2.H1 := by
  intro ρ hρ
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ρ ^ 4)
  refine ⟨N, ?_⟩
  intro W X Y hW hX hY hd hsmall A hA hmeet hspan
  let r : ℝ² → ℝ² → Prop := fun x y => line[ℝ, x, y] ∈ A
  let E := (X ×ˢ Y).filter (fun p => r p.1 p.2)
  have hlines : A.card ≤ E.card := by
    apply Finset.card_le_card_of_surjOn (fun p : ℝ² × ℝ² => line[ℝ, p.1, p.2])
    intro L hL
    obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := hmeet L hL
    obtain ⟨hxX, hxL⟩ := Finset.mem_filter.mp hx
    obtain ⟨hyY, hyL⟩ := Finset.mem_filter.mp hy
    have hxy : x ≠ y := fun h => Finset.disjoint_left.mp hd hxX (h ▸ hyY)
    obtain ⟨a, b, hab⟩ := hspan L hL
    have heq : line[ℝ, x, y] = L := by
      rw [hab] at hxL hyL ⊢
      exact affineSpan_pair_eq_of_mem_of_mem_of_ne hxL hyL hxy
    refine ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxX, hyY⟩, ?_⟩, heq⟩
    change line[ℝ, x, y] ∈ A
    rwa [heq]
  let c := fun (p : ℝ² × ℝ²) (y : ℝ²) => r p.1 y ∧ r p.2 y
  let T := ((X ×ˢ X) ×ˢ Y).filter (fun z => c z.1 z.2)
  let G := ((X ×ˢ X) ×ˢ (Y ×ˢ Y)).filter (fun z => c z.1 z.2.1 ∧ c z.1 z.2.2)
  let K := G.filter (fun z => z.1.1 ≠ z.1.2 ∧ z.2.1 ≠ z.2.2)
  have h₁ : (E.card : ℝ) ^ 2 ≤ Y.card * (T.card : ℝ) := GridCount.double_left X Y r
  have h₂ : (T.card : ℝ) ^ 2 ≤ (X.card : ℝ) ^ 2 * G.card := by
    simpa only [Finset.card_product, Nat.cast_mul, sq] using GridCount.double_right (X ×ˢ X) Y c
  have hXcard := Finset.card_le_card hX
  have hYcard := Finset.card_le_card hY
  have hloss : G.card ≤ K.card + 2 * W.card ^ 3 := calc
    G.card ≤ K.card + X.card * (Y.card * Y.card) + (X.card * X.card) * Y.card :=
      GridCount.diagonal_loss X Y G (Finset.filter_subset _ _)
    _ ≤ K.card + W.card * (W.card * W.card) + (W.card * W.card) * W.card := by gcongr
    _ = _ := by ring
  have hn : 1 / ρ ^ 4 < (W.card : ℝ) := hN.trans_le (by exact_mod_cast hW)
  have hlarge := (div_lt_iff₀ (by positivity : 0 < ρ ^ 4)).mp hn
  have hk : ρ ^ 4 * (W.card : ℝ) ^ 4 ≤ K.card :=
    GridCount.grid_estimate hρ (lt_trans (by positivity) hn) (Nat.cast_nonneg X.card)
      (Nat.cast_nonneg T.card) (Nat.cast_nonneg G.card) (by linarith) (by exact_mod_cast hsmall)
      (by exact_mod_cast hYcard) (hA.trans (by exact_mod_cast hlines)) h₁ h₂ (by exact_mod_cast hloss)
  let f := fun z : (ℝ² × ℝ²) × (ℝ² × ℝ²) => (z.1.1, z.1.2, z.2.1, z.2.2)
  have hf : Function.Injective f := by
    rintro ⟨⟨x, x'⟩, y, y'⟩ ⟨⟨u, u'⟩, v, v'⟩ h
    simpa [f, and_assoc] using h
  refine ⟨K.image f, ?_, ?_⟩
  · rwa [Finset.card_image_of_injective _ hf]
  · intro q hq
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨hzG, hxne, hyne⟩ := Finset.mem_filter.mp hz
    obtain ⟨hzprod, ⟨h11, h21⟩, h12, h22⟩ := Finset.mem_filter.mp hzG
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hzprod
    obtain ⟨hx₁, hx₂⟩ := Finset.mem_product.mp hx
    obtain ⟨hy₁, hy₂⟩ := Finset.mem_product.mp hy
    exact ⟨hx₁, hx₂, hxne, hy₁, hy₂, hyne, h11, h12, h21, h22⟩
