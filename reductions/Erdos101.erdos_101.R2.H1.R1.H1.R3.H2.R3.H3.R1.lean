import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R3

import Mathlib

/-!
For a collinear triple with affine parameter t, record the gains (1-t)/t
and 1-t on the two projections from its first coordinate. An observed
rectangle is balanced when its opposite products of gains agree. Both
rows and columns must be distinct, and all four edges must be present.

The first question asks for many balanced rectangles for the first gain.
The second asks when such a supply leads to many pairs of balanced
rectangles with the same distinguished triple, one in each projection.
Their sizes are normalized by the fourth and sixth powers of the point
count. No path of unbounded length or unknown point weight appears in
either question. The two anchor edges in a pair may be chosen independently.

The counting argument uses the Cauchy–Schwarz bound for four-cycles,
the C₄ case of Alexander Sidorenko's graph inequality. The paired
estimate applies to line-injective triples on the same set of points.
The input geometry and the reciprocal co-weight formulation come from
Jiho Lee's merged reduction.
-/

namespace OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R3_H3_R1

open Finset EuclideanGeometry SimpleGraph.TripartiteFromTriangles
open scoped Classical

namespace GeomCore

private lemma sq_sum_le_card_sq_sum {α : Type*} [Fintype α] (f : α → ℕ) :
    (∑ x, f x)^2 ≤ Fintype.card α * ∑ x, (f x)^2 := by
  simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : α => (1 : ℕ)) f

/-- Ordered rectangles, rooted at an edge. The opposite corner determines the rectangle. -/
theorem rectangle_bound {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (E : Finset (α × β)) :
    E.card^4 ≤ (Fintype.card α * Fintype.card β)^2 *
      ∑ e ∈ E, (E.filter (fun q => (e.1, q.2) ∈ E ∧ (q.1, e.2) ∈ E)).card := by
  classical
  let a (x : α) (y : β) : ℕ := if (x,y) ∈ E then 1 else 0
  let co (s : α × α) : ℕ := ∑ y : β, a s.1 y * a s.2 y
  have hedges : (∑ y : β, ∑ x : α, a x y) = E.card := by
    rw [Finset.sum_comm, ← Fintype.sum_prod_type (fun e : α × β => a e.1 e.2)]
    simpa only [a, Prod.mk.eta] using (Finset.card_eq_sum_ite (Finset.subset_univ E)).symm
  have hco : (∑ y : β, (∑ x : α, a x y)^2) = ∑ s : α × α, co s := by
    simp only [co, sq, Fintype.sum_mul_sum, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have hcorner (e : α × β) :
      (∑ q : α × β, a q.1 q.2 * a e.1 q.2 * a q.1 e.2) =
        (E.filter (fun q => (e.1, q.2) ∈ E ∧ (q.1, e.2) ∈ E)).card := by
    calc
      _ = ∑ q : α × β, if q ∈ E ∧ (e.1,q.2) ∈ E ∧ (q.1,e.2) ∈ E then 1 else 0 := by
        refine Finset.sum_congr rfl ?_
        rintro ⟨x,y⟩ _
        simp only [a]
        split_ifs <;> simp_all
      _ = _ := by
        rw [Finset.sum_boole]
        exact congrArg Finset.card (by ext q; simp)
  have hrect : (∑ s : α × α, (co s)^2) =
      ∑ e : α × β, a e.1 e.2 *
        (∑ q : α × β, a q.1 q.2 * a e.1 q.2 * a q.1 e.2) := by
    simp only [co, sq, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro x _
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun x' _ => ?_))
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun y' _ => by ring)
  have hfour : (∑ s : α × α, (co s)^2) =
      ∑ e ∈ E, (E.filter (fun q => (e.1, q.2) ∈ E ∧ (q.1, e.2) ∈ E)).card := by
    rw [hrect]
    simp_rw [hcorner]
    simp [a, ite_mul]
  have h₁ := sq_sum_le_card_sq_sum (fun y : β => ∑ x : α, a x y)
  rw [hedges, hco] at h₁
  have h₂ := sq_sum_le_card_sq_sum co
  rw [Fintype.card_prod, hfour] at h₂
  calc
    E.card^4 = (E.card^2)^2 := by ring
    _ ≤ (Fintype.card β * ∑ s : α × α, co s)^2 := Nat.pow_le_pow_left h₁ 2
    _ = (Fintype.card β)^2 * (∑ s : α × α, co s)^2 := mul_pow _ _ _
    _ ≤ _ := (Nat.mul_le_mul_left ((Fintype.card β)^2) h₂).trans (by ring_nf; rfl)

/-- The edges with at most `δ^3 n^2` rooted rectangles have density at most `δ`. -/
theorem few_rectangles_bound {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {E F : Finset (α × β)} (hFE : F ⊆ E)
    {n : ℕ} (hα : Fintype.card α ≤ n) (hβ : Fintype.card β ≤ n)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hsmall : ∀ e ∈ F,
      ((E.filter (fun q => (e.1, q.2) ∈ E ∧ (q.1, e.2) ∈ E)).card : ℝ) ≤
        δ^3 * (n : ℝ)^2) : (F.card : ℝ) ≤ δ * (n : ℝ)^2 := by
  classical
  have raw : (F.card : ℝ)^4 ≤ ((Fintype.card α : ℝ) * Fintype.card β)^2 *
      ∑ e ∈ F, ((F.filter (fun q => (e.1, q.2) ∈ F ∧ (q.1, e.2) ∈ F)).card : ℝ) := by
    exact_mod_cast rectangle_bound F
  have sides : ((Fintype.card α : ℝ) * Fintype.card β)^2 ≤ (n : ℝ)^4 := by
    calc
      _ ≤ ((n : ℝ) * n)^2 := by gcongr
      _ = _ := by ring
  have total : (∑ e ∈ F,
      ((F.filter (fun q => (e.1, q.2) ∈ F ∧ (q.1, e.2) ∈ F)).card : ℝ)) ≤
      (F.card : ℝ) * (δ^3 * (n : ℝ)^2) := by
    calc
      _ ≤ ∑ _e ∈ F, δ^3 * (n : ℝ)^2 := by
        apply Finset.sum_le_sum
        intro e he
        apply le_trans _ (hsmall e he)
        exact_mod_cast Finset.card_le_card (show
          F.filter (fun q => (e.1, q.2) ∈ F ∧ (q.1, e.2) ∈ F) ⊆
          E.filter (fun q => (e.1, q.2) ∈ E ∧ (q.1, e.2) ∈ E) by
          intro q hq
          obtain ⟨hq, ha, hb⟩ := Finset.mem_filter.mp hq
          exact Finset.mem_filter.mpr ⟨hFE hq, hFE ha, hFE hb⟩)
      _ = _ := by simp
  by_cases hzero : F.card = 0
  · simp only [hzero, Nat.cast_zero]
    positivity
  have hpos : 0 < (F.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hzero
  apply le_of_pow_le_pow_left₀ (n := 3) (by decide) (by positivity)
  apply (mul_le_mul_iff_left₀ hpos).mp
  calc
    (F.card : ℝ)^3 * (F.card : ℝ) = (F.card : ℝ)^4 := by ring
    _ ≤ _ := raw
    _ ≤ (n : ℝ)^4 * ((F.card : ℝ) * (δ^3 * (n : ℝ)^2)) :=
      mul_le_mul sides total (by positivity) (by positivity)
    _ = (δ * (n : ℝ)^2)^3 * (F.card : ℝ) := by ring

/-- Requiring distinct rows and distinct columns removes at most one row and one column. -/
theorem proper_rectangles_loss {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (E : Finset (α × β)) (e : α × β) :
    (E.filter (fun q => (e.1, q.2) ∈ E ∧ (q.1, e.2) ∈ E)).card ≤
      (E.filter (fun q => (e.1, q.2) ∈ E ∧ (q.1, e.2) ∈ E ∧
        q.1 ≠ e.1 ∧ q.2 ≠ e.2)).card + Fintype.card α + Fintype.card β := by
  classical
  let P := E.filter (fun q => (e.1, q.2) ∈ E ∧ (q.1, e.2) ∈ E ∧
    q.1 ≠ e.1 ∧ q.2 ≠ e.2)
  let R : Finset (α × β) := {e.1} ×ˢ Finset.univ
  let C : Finset (α × β) := Finset.univ ×ˢ {e.2}
  have cover : E.filter (fun q => (e.1, q.2) ∈ E ∧ (q.1, e.2) ∈ E) ⊆
      P ∪ (C ∪ R) := by
    intro q hq
    obtain ⟨hq, ha, hb⟩ := Finset.mem_filter.mp hq
    by_cases hx : q.1 = e.1
    · exact Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr hx, Finset.mem_univ _⟩))
    by_cases hy : q.2 = e.2
    · exact Finset.mem_union_right _ (Finset.mem_union_left _
        (Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_singleton.mpr hy⟩))
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hq, ha, hb, hx, hy⟩)
  have hu := Finset.card_union_le P (C ∪ R)
  have hv := Finset.card_union_le C R
  have hc := Finset.card_le_card cover
  have hrow : R.card = Fintype.card β := by simp [R]
  have hcol : C.card = Fintype.card α := by simp [C]
  change _ ≤ P.card + _ + _
  omega

/-- An injective edge projection transfers the scarcity bound to its original index set. -/
theorem few_proper_projection {ι V : Type*} [Fintype V] [DecidableEq V]
    {S T : Finset ι} (hST : S ⊆ T) (f : ι → V × V)
    (hf : Set.InjOn f (T : Set ι)) {δ : ℝ} (hδ : 0 ≤ δ)
    (hlarge : 4 ≤ δ^3 * (Fintype.card V : ℝ))
    (hsmall : ∀ e ∈ S, (((T.image f).filter (fun q =>
      ((f e).1, q.2) ∈ T.image f ∧ (q.1, (f e).2) ∈ T.image f ∧
      q.1 ≠ (f e).1 ∧ q.2 ≠ (f e).2)).card : ℝ) ≤
      (δ^3 / 2) * (Fintype.card V : ℝ)^2) :
    (S.card : ℝ) ≤ δ * (Fintype.card V : ℝ)^2 := by
  classical
  let E := T.image f
  have hsi : Set.InjOn f (S : Set ι) := hf.mono hST
  rw [← Finset.card_image_of_injOn hsi]
  apply few_rectangles_bound (E := E) (Finset.image_subset_image hST) le_rfl le_rfl hδ
  intro p hp
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hp
  have loss : ((E.filter (fun q => ((f e).1, q.2) ∈ E ∧ (q.1, (f e).2) ∈ E)).card : ℝ) ≤
      ((E.filter (fun q => ((f e).1, q.2) ∈ E ∧ (q.1, (f e).2) ∈ E ∧
        q.1 ≠ (f e).1 ∧ q.2 ≠ (f e).2)).card : ℝ) +
        (Fintype.card V : ℝ) + Fintype.card V := by
    exact_mod_cast proper_rectangles_loss E (f e)
  have scale := mul_le_mul_of_nonneg_right hlarge (Nat.cast_nonneg (α := ℝ) (Fintype.card V))
  have hse := hsmall e he
  change ((E.filter _).card : ℝ) ≤ _ at hse
  nlinarith only [loss, scale, hse]

/-- Two injective projections of the same dense family support many pairs of proper
rectangles through a common indexed edge. The two opposite corners are independent. -/
theorem paired_rectangles_lower {ι V : Type*} [Fintype V] [DecidableEq V]
    (T : Finset ι) (f g : ι → V × V)
    (hf : Set.InjOn f (T : Set ι)) (hg : Set.InjOn g (T : Set ι))
    {ρ : ℝ} (hρ : 0 < ρ) (hdense : ρ * (Fintype.card V : ℝ)^2 ≤ T.card)
    (hlarge : 4 ≤ (ρ / 4)^3 * (Fintype.card V : ℝ)) :
    let E := T.image f
    let F := T.image g
    (ρ / 2) * ((ρ / 4)^3 / 2)^2 * (Fintype.card V : ℝ)^6 ≤ ∑ e ∈ T,
      ((E.filter (fun q => ((f e).1, q.2) ∈ E ∧ (q.1, (f e).2) ∈ E ∧
        q.1 ≠ (f e).1 ∧ q.2 ≠ (f e).2)).card : ℝ) *
      ((F.filter (fun q => ((g e).1, q.2) ∈ F ∧ (q.1, (g e).2) ∈ F ∧
        q.1 ≠ (g e).1 ∧ q.2 ≠ (g e).2)).card : ℝ) := by
  classical
  let n : ℝ := Fintype.card V
  let K := ((ρ / 4)^3 / 2) * n^2
  let corners (p : ι → V × V) (e : ι) : ℝ :=
    (((T.image p).filter (fun q => ((p e).1, q.2) ∈ T.image p ∧
      (q.1, (p e).2) ∈ T.image p ∧ q.1 ≠ (p e).1 ∧ q.2 ≠ (p e).2)).card : ℝ)
  let bad (p : ι → V × V) := T.filter (fun e => corners p e < K)
  let S := T.filter (fun e => K ≤ corners f e ∧ K ≤ corners g e)
  have small (p : ι → V × V) (hp : Set.InjOn p (T : Set ι)) :
      ((bad p).card : ℝ) ≤ (ρ / 4) * n^2 := by
    apply few_proper_projection (Finset.filter_subset _ _) p hp (by positivity) hlarge
    exact fun e he => (Finset.mem_filter.mp he).2.le
  have cover : T ⊆ S ∪ (bad f ∪ bad g) := by
    intro e he
    by_cases ef : corners f e < K
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he,ef⟩))
    by_cases eg : corners g e < K
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he,eg⟩))
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, le_of_not_gt ef, le_of_not_gt eg⟩)
  have count : T.card ≤ S.card + (bad f).card + (bad g).card := by
    have h₀ := Finset.card_le_card cover
    have h₁ := Finset.card_union_le S (bad f ∪ bad g)
    have h₂ := Finset.card_union_le (bad f) (bad g)
    omega
  have count' : (T.card : ℝ) ≤ (S.card : ℝ) + (bad f).card + (bad g).card := by
    exact_mod_cast count
  have good : ρ / 2 * n^2 ≤ (S.card : ℝ) := by
    change ρ * n^2 ≤ _ at hdense
    linarith [small f hf, small g hg]
  have hK : 0 ≤ K := by dsimp [K]; positivity
  change _ ≤ ∑ e ∈ T, corners f e * corners g e
  calc
    _ = (ρ / 2 * n^2) * K^2 := by dsimp only [K, n]; ring
    _ ≤ (S.card : ℝ) * K^2 := mul_le_mul_of_nonneg_right good (sq_nonneg K)
    _ = ∑ _e ∈ S, K * K := by simp [sq]
    _ ≤ ∑ e ∈ S, corners f e * corners g e := by
      apply Finset.sum_le_sum
      intro e he
      obtain ⟨_, h₁, h₂⟩ := Finset.mem_filter.mp he
      exact mul_le_mul h₁ h₂ hK (hK.trans h₁)
    _ ≤ ∑ e ∈ T, corners f e * corners g e := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro e _ _
      dsimp only [corners]
      positivity

theorem rectangle_threshold {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ N : ℕ, ∀ n ≥ N, 4 ≤ (ρ / 4)^3 * (n : ℝ) := by
  have hp : 0 < (ρ / 4)^3 := by positivity
  obtain ⟨N, hN⟩ := exists_nat_ge (4 / (ρ / 4)^3)
  refine ⟨N, fun n hn => ?_⟩
  rw [mul_comm, ← div_le_iff₀ hp]
  exact hN.trans (by exact_mod_cast hn)

end GeomCore

namespace GeomShort

/-- A pair of anchored rectangle tests separates both gains into vertex factors.
The coordinate coloring lets the three resulting weights share one function. -/
theorem rectangle_weights {V : Type*} (T : Finset (V × V × V)) (t : (V × V × V) → ℝ)
    (g h : V → V → ℝˣ) (a b c d : V) (color : V → Fin 3)
    (roles : ∀ e ∈ T, color e.1 = 0 ∧ color e.2.1 = 1 ∧ color e.2.2 = 2)
    (gains : ∀ e ∈ T, t e * (g e.1 e.2.1 : ℝ) = 1 - t e ∧
      (h e.1 e.2.2 : ℝ) = 1 - t e)
    (rect : ∀ e ∈ T,
      g e.1 e.2.1 * g a b = g e.1 b * g a e.2.1 ∧
      h e.1 e.2.2 * h c d = h e.1 d * h c e.2.2) :
    ∃ u : V → ℝˣ,
      (∀ e ∈ T, (u e.2.2 : ℝ) =
        (1 - t e) * (u e.1 : ℝ) + t e * (u e.2.1 : ℝ)) ∧
      ∀ e₁ ∈ T, ∀ e₂ ∈ T, e₁.1 = e₂.1 →
        t e₁ * (u e₁.2.1 : ℝ) * (u e₂.2.2 : ℝ) =
        t e₂ * (u e₂.2.1 : ℝ) * (u e₁.2.2 : ℝ) := by
  classical
  let w (x : V) := g a b / g x b
  let v (x : V) := h c d / h x d
  obtain ⟨k, hk⟩ := Infinite.exists_notMem_finset
    (insert (0 : ℝ) (T.image (fun e => ((v e.1 / w e.1 : ℝˣ) : ℝ))))
  let s := Units.mk0 k (fun eq => hk (Finset.mem_insert.mpr (Or.inl eq)))
  let difference (x : V) : ℝ := (v x : ℝ) - (s * w x : ℝˣ)
  let u (x : V) : ℝˣ := if color x = 0 then
    if hn : difference x ≠ 0 then Units.mk0 (difference x) hn else 1
    else if color x = 1 then s * g a x else h c x
  have nonzero (e) (he : e ∈ T) : difference e.1 ≠ 0 := by
    intro vanish
    have eq : (v e.1 : ℝ) = k * (w e.1 : ℝ) := sub_eq_zero.mp vanish
    apply hk
    apply Finset.mem_insert_of_mem
    apply Finset.mem_image.mpr
    refine ⟨e, he, ?_⟩
    rw [Units.val_div_eq_div_val]
    exact (div_eq_iff (w e.1).ne_zero).mpr eq
  have parts (e) (he : e ∈ T) :
      (u e.1 : ℝ) = (v e.1 : ℝ) - k * (w e.1 : ℝ) ∧
      t e * (u e.2.1 : ℝ) = (1 - t e) * (k * (w e.1 : ℝ)) ∧
      (u e.2.2 : ℝ) = (1 - t e) * (v e.1 : ℝ) := by
    obtain ⟨cx, cy, cz⟩ := roles e he
    obtain ⟨ge, he'⟩ := gains e he
    obtain ⟨rg, rh⟩ := rect e he
    have gr : g a e.2.1 = g e.1 e.2.1 * w e.1 := by
      dsimp only [w]
      rw [← mul_div_assoc, eq_div_iff_mul_eq'']
      exact rg.symm
    have hr : h c e.2.2 = h e.1 e.2.2 * v e.1 := by
      dsimp only [v]
      rw [← mul_div_assoc, eq_div_iff_mul_eq'']
      exact rh.symm
    refine ⟨?_, ?_, ?_⟩
    · simp only [u, cx, if_true, dif_pos (nonzero e he)]
      rfl
    · simp [u, cy, gr, s]
      linear_combination k * (w e.1 : ℝ) * ge
    · simp [u, cz, hr, he']
  refine ⟨u, ?_, ?_⟩
  · intro e he
    obtain ⟨w₁, w₂, w₃⟩ := parts e he
    rw [w₁, w₂, w₃]
    ring
  · intro e₁ he₁ e₂ he₂ ex
    obtain ⟨_, wy₁, wz₁⟩ := parts e₁ he₁
    obtain ⟨_, wy₂, wz₂⟩ := parts e₂ he₂
    rw [wy₁, wy₂, wz₁, wz₂, ex]
    ring

/-- A co-weight supplies globally factored tables for both affine gains.
This converse applies before choosing either anchor or a coordinate coloring. -/
theorem rectangles_of_weights {V : Type*} (T : Finset (V × V × V)) (t : (V × V × V) → ℝ)
    (u : V → ℝˣ)
    (nondeg : ∀ e ∈ T, t e ≠ 0 ∧ 1 - t e ≠ 0)
    (affine : ∀ e ∈ T, (u e.2.2 : ℝ) =
      (1 - t e) * (u e.1 : ℝ) + t e * (u e.2.1 : ℝ))
    (cross : ∀ e₁ ∈ T, ∀ e₂ ∈ T, e₁.1 = e₂.1 →
      t e₁ * (u e₁.2.1 : ℝ) * (u e₂.2.2 : ℝ) =
      t e₂ * (u e₂.2.1 : ℝ) * (u e₁.2.2 : ℝ)) :
    ∃ g h : V → V → ℝˣ, (∀ e ∈ T, t e * (g e.1 e.2.1 : ℝ) = 1 - t e ∧
      (h e.1 e.2.2 : ℝ) = 1 - t e) ∧
      ∀ a b c d x y z, g x y * g a b = g x b * g a y ∧
        h x z * h c d = h x d * h c z := by
  classical
  have fact (x : V) : ∃ w v : ℝˣ, ∀ e ∈ T, e.1 = x →
      t e * (u e.2.1 : ℝ) = (1 - t e) * (w : ℝ) ∧
      (u e.2.2 : ℝ) = (1 - t e) * (v : ℝ) := by
    by_cases H : ∃ f ∈ T, f.1 = x
    · obtain ⟨f, hf, fx⟩ := H
      let tau := Units.mk0 (t f) (nondeg f hf).1
      let beta := Units.mk0 (1 - t f) (nondeg f hf).2
      refine ⟨tau * u f.2.1 / beta, u f.2.2 / beta, ?_⟩
      intro e he ex
      have ef := ex.trans fx.symm
      have ff := affine f hf
      have ee := affine e he
      rw [ef] at ee
      have cc := cross e he f hf ef
      rw [ff, ee] at cc
      have eq : (u f.1 : ℝ) *
          (t e * (u e.2.1 : ℝ) * (1 - t f) - (1 - t e) * (t f * (u f.2.1 : ℝ))) = 0 := by
        linear_combination cc
      have separated := sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left (u f.1).ne_zero)
      have zs : (u e.2.2 : ℝ) * (1 - t f) = (1 - t e) * (u f.2.2 : ℝ) := by
        rw [ee, ff]
        linear_combination separated
      constructor
      · simp only [Units.val_div_eq_div_val, Units.val_mul, Units.val_mk0, tau, beta]
        rw [← mul_div_assoc, eq_div_iff (nondeg f hf).2]
        exact separated
      · simp only [Units.val_div_eq_div_val, Units.val_mk0, beta]
        rw [← mul_div_assoc, eq_div_iff (nondeg f hf).2]
        exact zs
    · exact ⟨1, 1, fun e he ex => (H ⟨e, he, ex⟩).elim⟩
  choose w v props using fact
  refine ⟨fun x y => u y / w x, fun x z => u z / v x, ?_, ?_⟩
  · intro e he
    obtain ⟨ey, ez⟩ := props e.1 e he rfl
    simp only [Units.val_div_eq_div_val]
    rw [← mul_div_assoc, div_eq_iff (w e.1).ne_zero, div_eq_iff (v e.1).ne_zero]
    exact ⟨ey, ez⟩
  · intro a b c d x y z
    constructor <;> simp [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]

end GeomShort

namespace GeomLinear
open Finset
open scoped Classical

/-- Average over all three-colourings, prescribing one colour per position
of every triple.  Every distinct triple has exactly a 1/27 chance. -/
theorem role_thinning {V : Type*} [Fintype V] (T : Finset (V × V × V))
    (distinct : ∀ e∈T, e.1≠e.2.1 ∧ e.1≠e.2.2 ∧ e.2.1≠e.2.2) :
    ∃ c : V→Fin 3, ∃ T'⊆T, T.card≤27*T'.card ∧
      ∀ e∈T', c e.1=0 ∧ c e.2.1=1 ∧ c e.2.2=2 := by
  classical
  let good (c : V→Fin 3) (e : V×V×V) := c e.1=0 ∧ c e.2.1=1 ∧ c e.2.2=2
  let colors : Finset (V→Fin 3) := univ
  have once (e : V×V×V) (he : e∈T) :
      colors.card≤27*(colors.filter (fun c => good c e)).card := by
    obtain ⟨xy,xz,yz⟩ := distinct e he
    let pts : Finset V := {e.1,e.2.1,e.2.2}
    let paint (x:V) : Fin 3 := if x=e.1 then 0 else if x=e.2.1 then 1 else 2
    let slots (x:V) : Finset (Fin 3) := if x∈pts then {paint x} else univ
    have hp : pts.card=3 := by simp [pts,xy,xz,yz]
    have hpts : (∏ x : V, if x∈pts then (3:ℕ) else 1) = 27 := by
      rw [Fintype.prod_ite_mem]
      simp [hp]
    have prod : 27*(Fintype.piFinset slots).card = colors.card := by
      rw [←hpts,Fintype.card_piFinset,←Finset.prod_mul_distrib]
      calc
        _ = ∏ _x : V, (3:ℕ) := by
          apply Finset.prod_congr rfl
          intro x _
          by_cases hx : x∈pts <;> simp [slots,hx]
        _ = colors.card := by simp [colors]
    have sub : Fintype.piFinset slots ⊆ colors.filter (fun c => good c e) := by
      intro c hc
      have cs := Fintype.mem_piFinset.mp hc
      refine mem_filter.mpr ⟨mem_univ _,?_,?_,?_⟩
      · simpa [slots,pts,paint] using cs e.1
      · simpa [slots,pts,paint,xy.symm] using cs e.2.1
      · simpa [slots,pts,paint,xz.symm,yz.symm] using cs e.2.2
    exact prod.symm.le.trans (Nat.mul_le_mul_left _ (card_le_card sub))
  obtain ⟨c,-,best⟩ := Finset.exists_max_image colors (fun c => (T.filter (good c)).card)
    (show colors.Nonempty from ⟨fun _ => 0,mem_univ _⟩)
  refine ⟨c,T.filter (good c),filter_subset ..,?_,fun _ h => (mem_filter.mp h).2⟩
  have count : (∑ e∈T, (colors.filter (fun c => good c e)).card) =
      ∑ c∈colors, (T.filter (good c)).card := by
    exact Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s:=T) (t:=colors) (fun e c => good c e)
  have inc : T.card*colors.card ≤ 27*(∑ c∈colors, (T.filter (good c)).card) := calc
    _ = ∑ _e∈T, colors.card := by simp
    _ ≤ ∑ e∈T, 27*(colors.filter (fun c => good c e)).card := sum_le_sum once
    _ = _ := by rw [←Finset.mul_sum,count]
  have cap : (∑ b∈colors, (T.filter (good b)).card) ≤ colors.card*(T.filter (good c)).card := by
    simpa using (sum_le_sum best : (∑ b∈colors, (T.filter (good b)).card) ≤
      ∑ _b∈colors, (T.filter (good c)).card)
  have cp : 0<colors.card := card_pos.mpr ⟨fun _ => 0,mem_univ _⟩
  have all := inc.trans (Nat.mul_le_mul_left 27 cap)
  apply Nat.le_of_mul_le_mul_right _ cp
  simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using all

end GeomLinear

namespace GeomMark

open SimpleGraph.TripartiteFromTriangles

/-- Distinct marked triples give distinct first-to-second edges. -/
theorem proj_xy {X Y Z : Type*} {T : Finset (X × Y × Z)} (h : ExplicitDisjoint T) :
    (T : Set (X × Y × Z)).InjOn (fun e => (e.1, e.2.1)) := by
  rintro ⟨x, y, z⟩ hm ⟨x', y', z'⟩ hn eq
  change (x, y) = (x', y') at eq
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
  obtain rfl := h.inj₂ hm hn
  rfl

/-- Distinct marked triples give distinct first-to-third edges. -/
theorem proj_xz {X Y Z : Type*} {T : Finset (X × Y × Z)} (h : ExplicitDisjoint T) :
    (T : Set (X × Y × Z)).InjOn (fun e => (e.1, e.2.2)) := by
  rintro ⟨x, y, z⟩ hm ⟨x', y', z'⟩ hn eq
  change (x, z) = (x', z') at eq
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
  obtain rfl := h.inj₁ hm hn
  rfl

/-- Restricting the marked family preserves all three pair injections. -/
theorem subfamily {X Y Z : Type*} {T U : Finset (X × Y × Z)}
    (h : ExplicitDisjoint T) (s : U ⊆ T) : ExplicitDisjoint U :=
  ⟨fun _ _ _ _ he hf => h.inj₀ (s he) (s hf),
   fun _ _ _ _ he hf => h.inj₁ (s he) (s hf),
   fun _ _ _ _ he hf => h.inj₂ (s he) (s hf)⟩

/-- A proper affine triple has two nonzero barycentric coefficients. -/
theorem nondeg {E : Type*} [AddCommGroup E] [Module ℝ E] {x y z : E} {t : ℝ}
    (hx : x ≠ z) (hy : y ≠ z) (aff : z = (1 - t) • x + t • y) :
    t ≠ 0 ∧ 1 - t ≠ 0 := by
  constructor
  · rintro rfl
    exact hx (by simpa using aff.symm)
  · intro zero
    have one : t = 1 := by linarith
    rw [one] at aff
    exact hy (by simpa using aff.symm)

end GeomMark

namespace GeomAnchor

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles Finset
open scoped Classical

private theorem image_four {X : Type*} [DecidableEq X] (f : Fin 4 → X) :
    univ.image f = {f 0,f 1,f 2,f 3} := by
  rw [show (univ : Finset (Fin 4))={0,1,2,3} by decide]
  simp

private theorem image_sixteen {X : Type*} [DecidableEq X] (f : Fin 4 × Fin 4 → X) :
    univ.image f = {f (0,0),f (0,1),f (0,2),f (0,3),f (1,0),f (1,1),f (1,2),f (1,3),f (2,0),f (2,1),f (2,2),f (2,3),f (3,0),f (3,1),f (3,2),f (3,3)} := by
  rw [show (univ : Finset (Fin 4 × Fin 4))={(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(1,2),(1,3),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3)} by decide]
  simp

private theorem injective_full_image {X I : Type*} [Fintype I] [DecidableEq X] (f : I→X)
    (hc : (univ.image f).card=Fintype.card I) : Function.Injective f := by
  simpa using (Finset.card_image_iff.mp (show (univ.image f).card=(univ:Finset I).card by
    simpa using hc))

theorem compact_anchors (W B : Finset ℝ²) (L : AffineSubspace ℝ ℝ²) :
    (L ∈ linesWithPointsFor 4 (W : Set ℝ²) ∧ (∀q∈B, q∉L) ∧
      ∃ x∈W\B, ∃ y∈W\B, ∃ z∈W\B, ∃ w∈W\B,
      ({x,y,z,w}:Finset ℝ²).card=4 ∧ x∈L ∧ y∈L ∧ z∈L ∧ w∈L ∧
      ∃ a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ a₃ b₃ c₃ d₃ a₄ b₄ c₄ d₄ : ℝ²,
      ({a₁,b₁,c₁,d₁,a₂,b₂,c₂,d₂,a₃,b₃,c₃,d₃,a₄,b₄,c₄,d₄}:Finset ℝ²) ⊆ B ∧
      ({a₁,b₁,c₁,d₁,a₂,b₂,c₂,d₂,a₃,b₃,c₃,d₃,a₄,b₄,c₄,d₄}:Finset ℝ²).card=16 ∧
      line[ℝ,a₁,b₁] ≠ line[ℝ,c₁,d₁] ∧ x∈line[ℝ,a₁,b₁] ∧ x∈line[ℝ,c₁,d₁] ∧
      line[ℝ,a₂,b₂] ≠ line[ℝ,c₂,d₂] ∧ y∈line[ℝ,a₂,b₂] ∧ y∈line[ℝ,c₂,d₂] ∧
      line[ℝ,a₃,b₃] ≠ line[ℝ,c₃,d₃] ∧ z∈line[ℝ,a₃,b₃] ∧ z∈line[ℝ,c₃,d₃] ∧
      line[ℝ,a₄,b₄] ≠ line[ℝ,c₄,d₄] ∧ w∈line[ℝ,a₄,b₄] ∧ w∈line[ℝ,c₄,d₄]) ↔
    (L ∈ linesWithPointsFor 4 (W : Set ℝ²) ∧ (∀q∈B, q∉L) ∧
      ∃ v : Fin 4 ↪ W, ∃ b : Fin 4 × Fin 4 ↪ B, ∀ i,
        (v i : ℝ²)∈L ∧
        let l := line[ℝ,(b (i,0):ℝ²),(b (i,1):ℝ²)]
        let m := line[ℝ,(b (i,2):ℝ²),(b (i,3):ℝ²)]
        l≠m ∧ (v i:ℝ²)∈l ∧ (v i:ℝ²)∈m) := by
  constructor
  · rintro ⟨four,avoid,x,hx,y,hy,z,hz,w,hw,cv,xL,yL,zL,wL,
        a₁,b₁,c₁,d₁,a₂,b₂,c₂,d₂,a₃,b₃,c₃,d₃,a₄,b₄,c₄,d₄,sub,cb,
        n1,a1,b1,n2,a2,b2,n3,a3,b3,n4,a4,b4⟩
    let vs : Fin 4 → ℝ² := ![x,y,z,w]
    let bs : Fin 4 × Fin 4 → ℝ² := fun q => (![![a₁,b₁,c₁,d₁],![a₂,b₂,c₂,d₂],![a₃,b₃,c₃,d₃],![a₄,b₄,c₄,d₄]]) q.1 q.2
    have vmem (i : Fin 4) : vs i∈W := by
      fin_cases i
      · exact (mem_sdiff.mp hx).1
      · exact (mem_sdiff.mp hy).1
      · exact (mem_sdiff.mp hz).1
      · exact (mem_sdiff.mp hw).1
    have bmem (i : Fin 4 × Fin 4) : bs i∈B := by
      apply sub
      have h := mem_image_of_mem bs (mem_univ i)
      rw [image_sixteen] at h
      exact h
    have vi : Function.Injective vs := by
      apply injective_full_image
      rw [image_four]
      exact cv
    have bi : Function.Injective bs := by
      apply injective_full_image
      rw [image_sixteen]
      exact cb
    let ve : Fin 4 ↪ W :=
      ⟨fun i => ⟨vs i,vmem i⟩,fun _ _ h => vi (congrArg Subtype.val h)⟩
    let be : Fin 4 × Fin 4 ↪ B :=
      ⟨fun i => ⟨bs i,bmem i⟩,fun _ _ h => bi (congrArg Subtype.val h)⟩
    refine ⟨four,avoid,ve,be,?_⟩
    intro i
    fin_cases i
    · exact ⟨xL,n1,a1,b1⟩
    · exact ⟨yL,n2,a2,b2⟩
    · exact ⟨zL,n3,a3,b3⟩
    · exact ⟨wL,n4,a4,b4⟩
  · rintro ⟨four,avoid,ve,be,row⟩
    let v : Fin 4 → ℝ² := fun i => (ve i:ℝ²)
    let b : Fin 4 × Fin 4 → ℝ² := fun i => (be i:ℝ²)
    have vi : Function.Injective v := Subtype.val_injective.comp ve.injective
    have bi : Function.Injective b := Subtype.val_injective.comp be.injective
    have vgood (i : Fin 4) : v i∈W\B := mem_sdiff.mpr
      ⟨(ve i).property,fun h => avoid (v i) h (row i).1⟩
    have vc : ({v 0,v 1,v 2,v 3}:Finset ℝ²).card=4 := by
      rw [←image_four,card_image_of_injective _ vi]
      decide
    have bc : ({b (0,0),b (0,1),b (0,2),b (0,3),b (1,0),b (1,1),b (1,2),b (1,3),b (2,0),b (2,1),b (2,2),b (2,3),b (3,0),b (3,1),b (3,2),b (3,3)}:Finset ℝ²).card=16 := by
      rw [←image_sixteen,card_image_of_injective _ bi]
      decide
    have bsub : ({b (0,0),b (0,1),b (0,2),b (0,3),b (1,0),b (1,1),b (1,2),b (1,3),b (2,0),b (2,1),b (2,2),b (2,3),b (3,0),b (3,1),b (3,2),b (3,3)}:Finset ℝ²) ⊆ B := by
      rw [←image_sixteen]
      intro x hx
      obtain ⟨i,-,rfl⟩ := mem_image.mp hx
      exact (be i).property
    exact ⟨four,avoid,v 0,vgood 0,v 1,vgood 1,v 2,vgood 2,v 3,vgood 3,vc,
      (row 0).1,(row 1).1,(row 2).1,(row 3).1,b (0,0),b (0,1),b (0,2),b (0,3),b (1,0),b (1,1),b (1,2),b (1,3),b (2,0),b (2,1),b (2,2),b (2,3),b (3,0),b (3,1),b (3,2),b (3,3),
      bsub,bc,(row 0).2.1,(row 0).2.2.1,(row 0).2.2.2,(row 1).2.1,(row 1).2.2.1,(row 1).2.2.2,(row 2).2.1,(row 2).2.2.1,(row 2).2.2.2,(row 3).2.1,(row 3).2.2.1,(row 3).2.2.2⟩

end GeomAnchor

namespace GeomAverage
open Finset
open scoped Classical

/-- A positive density of pairs of corner patterns gives four fixed anchor
coordinates that work at a positive density of their common distinguished triples. -/
theorem common_roots {ι V : Type*} [Fintype V] [Nonempty V]
    (T : Finset ι) (P Q : ι → Finset (V × V)) (δ : ℝ)
    (mass : δ*(Fintype.card V : ℝ)^6 ≤
      ∑ e∈T, ((P e).card : ℝ)*(Q e).card) :
    ∃ a b : V × V, δ*(Fintype.card V : ℝ)^2 ≤
      ((T.filter (fun e => a∈P e ∧ b∈Q e)).card : ℝ) := by
  classical
  have count : (∑ r : ((V × V) × (V × V)), ((T.filter (fun e => r.1∈P e ∧ r.2∈Q e)).card : ℝ)) =
      ∑ e∈T, ((P e).card : ℝ)*(Q e).card := by
    calc
      _ = ∑ r : ((V × V) × (V × V)), ∑ e∈T, if r.1∈P e ∧ r.2∈Q e then (1:ℝ) else 0 := by
        apply sum_congr rfl
        intro r _
        rw [Finset.sum_boole]
      _ = ∑ e∈T, ∑ r : ((V × V) × (V × V)), if r.1∈P e ∧ r.2∈Q e then (1:ℝ) else 0 := sum_comm
      _ = _ := by
        apply sum_congr rfl
        intro e _
        rw [Finset.sum_boole]
        have filter_eq : (univ : Finset ((V × V) × (V × V))).filter
            (fun r => r.1∈P e ∧ r.2∈Q e) = (P e).product (Q e) := by
          ext r
          simp
        rw [filter_eq]
        exact_mod_cast Finset.card_product (P e) (Q e)
  by_contra! bad
  have lt : (∑ r : ((V × V) × (V × V)), ((T.filter (fun e => r.1∈P e ∧ r.2∈Q e)).card : ℝ)) <
      ∑ _r : ((V × V) × (V × V)), δ*(Fintype.card V : ℝ)^2 :=
    sum_lt_sum_of_nonempty univ_nonempty (fun r _ => bad r.1 r.2)
  rw [count] at lt
  have rhs : (∑ _r : ((V × V) × (V × V)), δ*(Fintype.card V : ℝ)^2) = δ*(Fintype.card V : ℝ)^6 := by
    simp [Fintype.card_prod]
    ring
  exact (not_lt_of_ge mass) (lt.trans_eq rhs)

theorem first_of_pair {ι V : Type*} [Fintype V] [Nonempty V]
    (T : Finset ι) (P Q : ι → Finset (V × V)) (δ : ℝ)
    (mass : δ*(Fintype.card V : ℝ)^6 ≤ ∑ e∈T, ((P e).card : ℝ)*(Q e).card) :
    δ*(Fintype.card V : ℝ)^4 ≤ ∑ e∈T, ((P e).card : ℝ) := by
  have qBound (e : ι) : ((Q e).card : ℝ) ≤ (Fintype.card V : ℝ)^2 := by
    exact_mod_cast (by simpa [Fintype.card_prod,pow_two] using
      (card_le_univ (Q e)) : (Q e).card ≤ (Fintype.card V)^2)
  have npos : 0<(Fintype.card V : ℝ)^2 := pow_pos (by exact_mod_cast Fintype.card_pos) 2
  apply (le_of_mul_le_mul_right _ npos)
  calc
    _ = δ*(Fintype.card V : ℝ)^6 := by ring
    _ ≤ _ := mass
    _ ≤ ∑ e∈T, ((P e).card : ℝ)*(Fintype.card V : ℝ)^2 :=
      sum_le_sum (fun e _ => mul_le_mul_of_nonneg_left (qBound e) (Nat.cast_nonneg _))
    _ = _ := (sum_mul ..).symm

theorem size_of_first {ι V : Type*} [Fintype V] [Nonempty V]
    (T : Finset ι) (P : ι → Finset (V × V)) (μ : ℝ)
    (mass : μ*(Fintype.card V : ℝ)^4 ≤ ∑ e∈T, ((P e).card : ℝ)) :
    μ*(Fintype.card V : ℝ)^2 ≤ T.card := by
  have pBound (e : ι) : ((P e).card : ℝ) ≤ (Fintype.card V : ℝ)^2 := by
    exact_mod_cast (by simpa [Fintype.card_prod,pow_two] using
      (card_le_univ (P e)) : (P e).card ≤ (Fintype.card V)^2)
  have npos : 0<(Fintype.card V : ℝ)^2 := pow_pos (by exact_mod_cast Fintype.card_pos) 2
  apply (le_of_mul_le_mul_right _ npos)
  calc
    _ = μ*(Fintype.card V : ℝ)^4 := by ring
    _ ≤ _ := mass
    _ ≤ ∑ _e∈T, (Fintype.card V : ℝ)^2 := sum_le_sum (fun e _ => pBound e)
    _ = _ := by simp

end GeomAverage

private theorem fiber_size (W : Finset ℝ²) (T : Finset (W×W×W))
    (inj : Set.InjOn (fun e : W×W×W => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) T)
    (x : W) : (T.filter (fun e => e.1=x)).card≤W.card := by
  classical
  let F := T.filter (fun e => e.1=x)
  have emb : Set.InjOn (fun e : W×W×W => e.2.1) F := by
    intro e he f hf eq
    obtain ⟨he',hex⟩ := mem_filter.mp he
    obtain ⟨hf',hfx⟩ := mem_filter.mp hf
    apply inj he' hf'
    change e.2.1 = f.2.1 at eq
    change line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] = line[ℝ, (f.1 : ℝ²), (f.2.1 : ℝ²)]
    rw [show e.1=f.1 from hex.trans hfx.symm,eq]
  calc
    F.card = (F.image (fun e => e.2.1)).card := (card_image_of_injOn emb).symm
    _ ≤ Fintype.card W := card_le_univ _
    _ = _ := Fintype.card_coe W

/-- A true reciprocal weighting gives two balanced tables on the entire plane
of vertex pairs. The two C₄ counts then have a common set of rich roots. -/
private theorem parent_joint (parent : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R3.H3) :
    ∀ (C : ℕ) (η : ℝ), 0<η → ∃ δ : ℝ, 0<δ ∧ ∃ N : ℕ,
    ∀ (W B : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)), N≤W.card →
    NonCollinearFor 5 (W : Set ℝ²) → B⊆W → (B.card : ℝ)^2≤C*W.card →
    η*(W.card : ℝ)^2≤A.card → (∀ L∈A, L∈linesWithPointsFor 4 (W : Set ℝ²) ∧ (∀ q∈B, q∉L) ∧
      ∃ v : Fin 4 ↪ W, ∃ b : Fin 4 × Fin 4 ↪ B, ∀ i,
        let l := line[ℝ, (b (i,0) : ℝ²), (b (i,1) : ℝ²)]
        let m := line[ℝ, (b (i,2) : ℝ²), (b (i,3) : ℝ²)]
        (v i : ℝ²)∈L ∧ l≠m ∧ (v i : ℝ²)∈l ∧ (v i : ℝ²)∈m) →
    let V := W × W × W
    let i (e : V) := (e.1,e.2.1)
    let j (e : V) := (e.1,e.2.2)
    let l (e : V) := line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]
    let ok (T : Finset V) (t : V → ℝ) (g h : W → W → ℝˣ) :=
      ExplicitDisjoint T ∧ Set.InjOn l T ∧ ∀ e∈T,
        e.1≠e.2.1 ∧ e.1≠e.2.2 ∧ e.2.1≠e.2.2 ∧ l e∈A ∧
        (e.2.2 : ℝ²)=(1-t e) • (e.1 : ℝ²)+t e • (e.2.1 : ℝ²) ∧
        t e*(g e.1 e.2.1 : ℝ)=1-t e ∧ (h e.1 e.2.2 : ℝ)=1-t e
    let R (E : Finset (W × W)) (u : W → W → ℝˣ) (p : W × W) := E.filter fun q =>
      (p.1,q.2)∈E ∧ (q.1,p.2)∈E ∧ q.1≠p.1 ∧ q.2≠p.2 ∧
      u p.1 p.2*u q.1 q.2=u p.1 q.2*u q.1 p.2
    ∃ T t g h, ok T t g h ∧
      δ*(W.card : ℝ)^6 ≤ ∑ e∈T,
        ((R (T.image i) g (i e)).card : ℝ)*(R (T.image j) h (j e)).card := by
  classical
  intro C η hη
  obtain ⟨ρ,hρ,K,select⟩ := parent C η hη
  obtain ⟨K',threshold⟩ := GeomCore.rectangle_threshold hρ
  refine ⟨(ρ/2)*((ρ/4)^3/2)^2,by positivity,max K K',?_⟩
  intro W B A hW h5 sub small dense data
  have empty : A.filter (fun L => ∃ b∈B,b∈L) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro L hin
    obtain ⟨hL,b,hB,hon⟩ := mem_filter.mp hin
    exact (data L hL).2.1 b hB hon
  obtain ⟨T,disj,count,inj,pts,u,t,aff,cross⟩ :=
    select W B ((le_max_left ..).trans hW) h5 sub small A dense (by simp [empty])
      (fun T₀ hi _ x => fiber_size W T₀ hi x)
      (fun L hL => (GeomAnchor.compact_anchors W B L).mpr (data L hL))
  have nd (e) (he : e∈T) : t e≠0 ∧ 1-t e≠0 :=
    GeomMark.nondeg (fun eq => (pts e he).2.1 (Subtype.ext eq))
      (fun eq => (pts e he).2.2.1 (Subtype.ext eq)) (aff e he).1
  obtain ⟨g,h,values,balanced⟩ := GeomShort.rectangles_of_weights T t
    (fun x : W => u (x:ℝ²)) nd (fun e he => (aff e he).2) cross
  let i (e : W×W×W) := (e.1,e.2.1)
  let j (e : W×W×W) := (e.1,e.2.2)
  let R (E : Finset (W×W)) (v : W→W→ℝˣ) (p : W×W) :=
    E.filter (fun q => (p.1,q.2)∈E ∧ (q.1,p.2)∈E ∧ q.1≠p.1 ∧ q.2≠p.2 ∧
      v p.1 p.2*v q.1 q.2=v p.1 q.2*v q.1 p.2)
  have clear (E : Finset (W×W)) (v : W→W→ℝˣ) (p : W×W)
      (hv : ∀ a b, v p.1 p.2*v a b=v p.1 b*v a p.2) :
      R E v p=E.filter (fun q => (p.1,q.2)∈E ∧ (q.1,p.2)∈E ∧ q.1≠p.1 ∧ q.2≠p.2) := by
    apply filter_congr
    intro q _
    simp only [hv q.1 q.2,and_true]
  refine ⟨T,t,g,h,⟨disj,inj,?_⟩,?_⟩
  · intro e he
    obtain ⟨xy,xz,yz,lineIn⟩ := pts e he
    exact ⟨xy,xz,yz,lineIn,(aff e he).1,values e he⟩
  · have total := GeomCore.paired_rectangles_lower T i j (GeomMark.proj_xy disj)
      (GeomMark.proj_xz disj) hρ (by simpa only [Fintype.card_coe] using count)
      (by simpa only [Fintype.card_coe] using threshold W.card ((le_max_right ..).trans hW))
    change _ ≤ ∑ e∈T, ((R (T.image i) g (i e)).card : ℝ)*(R (T.image j) h (j e)).card
    have cg e := clear (T.image i) g (i e) (fun a b =>
      (balanced a b a b (i e).1 (i e).2 (i e).2).1)
    have ch e := clear (T.image j) h (j e) (fun a b =>
      (balanced a b a b (j e).1 (j e).2 (j e).2).2)
    simp_rw [cg,ch]
    simp only [Fintype.card_coe] at total
    refine total.trans_eq (Finset.sum_congr rfl (fun e _ => ?_))
    congr 2 <;> exact congrArg Finset.card (by ext q; simp only [mem_filter, mem_image])


/-- Positive density of observed balanced rectangles in the first projected graph. -/
def H1 : Prop :=
  ∀ (C : ℕ) (η : ℝ), 0<η → ∃ μ : ℝ, 0<μ ∧ ∃ N : ℕ,
  ∀ (W B : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)), N≤W.card →
    NonCollinearFor 5 (W : Set ℝ²) → B⊆W → (B.card : ℝ)^2≤C*W.card →
    η*(W.card : ℝ)^2≤A.card → (∀ L∈A, L∈linesWithPointsFor 4 (W : Set ℝ²) ∧ (∀ q∈B, q∉L) ∧
      ∃ v : Fin 4 ↪ W, ∃ b : Fin 4 × Fin 4 ↪ B, ∀ i,
        let l := line[ℝ, (b (i,0) : ℝ²), (b (i,1) : ℝ²)]
        let m := line[ℝ, (b (i,2) : ℝ²), (b (i,3) : ℝ²)]
        (v i : ℝ²)∈L ∧ l≠m ∧ (v i : ℝ²)∈l ∧ (v i : ℝ²)∈m) →
    let V := W × W × W
    let i (e : V) := (e.1,e.2.1)
    let l (e : V) := line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]
    let ok (T : Finset V) (t : V → ℝ) (g h : W → W → ℝˣ) :=
      ExplicitDisjoint T ∧ Set.InjOn l T ∧ ∀ e∈T,
        e.1≠e.2.1 ∧ e.1≠e.2.2 ∧ e.2.1≠e.2.2 ∧ l e∈A ∧
        (e.2.2 : ℝ²)=(1-t e) • (e.1 : ℝ²)+t e • (e.2.1 : ℝ²) ∧
        t e*(g e.1 e.2.1 : ℝ)=1-t e ∧ (h e.1 e.2.2 : ℝ)=1-t e
    let R (E : Finset (W × W)) (u : W → W → ℝˣ) (p : W × W) := E.filter fun q =>
      (p.1,q.2)∈E ∧ (q.1,p.2)∈E ∧ q.1≠p.1 ∧ q.2≠p.2 ∧
      u p.1 p.2*u q.1 q.2=u p.1 q.2*u q.1 p.2
    ∃ T t g h, ok T t g h ∧
      μ*(W.card : ℝ)^4 ≤ ∑ e∈T, ((R (T.image i) g (i e)).card : ℝ)

/-- Positive density for the first rectangle pattern can be upgraded to
pairs of observed balanced rectangles through the same marked triple. -/
def H2 : Prop :=
  ∀ (C : ℕ) (μ : ℝ), 0<μ → ∃ δ : ℝ, 0<δ ∧ ∃ N : ℕ,
  ∀ (W B : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)), N≤W.card →
    NonCollinearFor 5 (W : Set ℝ²) → B⊆W → (B.card : ℝ)^2≤C*W.card →
    (∀ L∈A, L∈linesWithPointsFor 4 (W : Set ℝ²) ∧ (∀ q∈B, q∉L) ∧
      ∃ v : Fin 4 ↪ W, ∃ b : Fin 4 × Fin 4 ↪ B, ∀ i,
        let l := line[ℝ, (b (i,0) : ℝ²), (b (i,1) : ℝ²)]
        let m := line[ℝ, (b (i,2) : ℝ²), (b (i,3) : ℝ²)]
        (v i : ℝ²)∈L ∧ l≠m ∧ (v i : ℝ²)∈l ∧ (v i : ℝ²)∈m) →
    let V := W × W × W
    let i (e : V) := (e.1,e.2.1)
    let j (e : V) := (e.1,e.2.2)
    let l (e : V) := line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]
    let ok (T : Finset V) (t : V → ℝ) (g h : W → W → ℝˣ) :=
      ExplicitDisjoint T ∧ Set.InjOn l T ∧ ∀ e∈T,
        e.1≠e.2.1 ∧ e.1≠e.2.2 ∧ e.2.1≠e.2.2 ∧ l e∈A ∧
        (e.2.2 : ℝ²)=(1-t e) • (e.1 : ℝ²)+t e • (e.2.1 : ℝ²) ∧
        t e*(g e.1 e.2.1 : ℝ)=1-t e ∧ (h e.1 e.2.2 : ℝ)=1-t e
    let R (E : Finset (W × W)) (u : W → W → ℝˣ) (p : W × W) := E.filter fun q =>
      (p.1,q.2)∈E ∧ (q.1,p.2)∈E ∧ q.1≠p.1 ∧ q.2≠p.2 ∧
      u p.1 p.2*u q.1 q.2=u p.1 q.2*u q.1 p.2
    ∀ T₀ t₀ g₀ h₀, ok T₀ t₀ g₀ h₀ →
      μ*(W.card : ℝ)^4 ≤ ∑ e∈T₀, ((R (T₀.image i) g₀ (i e)).card : ℝ) →
      ∃ T t g h, ok T t g h ∧ T.image l⊆T₀.image l ∧
      δ*(W.card : ℝ)^6 ≤ ∑ e∈T,
        ((R (T.image i) g (i e)).card : ℝ)*(R (T.image j) h (j e)).card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R3.H3 := by
  classical
  intro first second C η hη
  obtain ⟨μ,hμ,N₁,one⟩ := first C η hη
  obtain ⟨δ,hδ,N₂,two⟩ := second C μ hμ
  refine ⟨δ/27,by positivity,max 1 (max N₁ N₂),?_⟩
  intro W B hW h5 sub small A density _pencil _fiber raw
  have npos : 0<W.card := by omega
  let _ : Nonempty W := (card_pos.mp npos).to_subtype
  have data := fun L hL => (GeomAnchor.compact_anchors W B L).mp (raw L hL)
  obtain ⟨T₀,t₀,g₀,h₀,mark₀,firstMass⟩ :=
    one W B A (by omega) h5 sub small density data
  obtain ⟨T,t,g,h,⟨disj,inj,marked⟩,_same,mass⟩ :=
    two W B A (by omega) h5 sub small data T₀ t₀ g₀ h₀ mark₀ firstMass
  let i (e : W×W×W) := (e.1,e.2.1)
  let j (e : W×W×W) := (e.1,e.2.2)
  let R (E : Finset (W×W)) (v : W→W→ℝˣ) (p : W×W) :=
    E.filter fun q => (p.1,q.2)∈E ∧ (q.1,p.2)∈E ∧ q.1≠p.1 ∧ q.2≠p.2 ∧
      v p.1 p.2*v q.1 q.2=v p.1 q.2*v q.1 p.2
  let P e := R (T.image i) g (i e)
  let Q e := R (T.image j) h (j e)
  obtain ⟨a,b,frequent⟩ := GeomAverage.common_roots T P Q δ
    (by simpa only [Fintype.card_coe] using mass)
  let U := T.filter (fun e => a∈P e ∧ b∈Q e)
  have ut : U⊆T := filter_subset ..
  obtain ⟨color,V,vu,kept,roles⟩ := GeomLinear.role_thinning U (fun e he =>
    ⟨(marked e (ut he)).1,(marked e (ut he)).2.1,(marked e (ut he)).2.2.1⟩)
  have vt := vu.trans ut
  have eqns (e) (he : e∈V) :
      g e.1 e.2.1*g a.1 a.2=g e.1 a.2*g a.1 e.2.1 ∧
      h e.1 e.2.2*h b.1 b.2=h e.1 b.2*h b.1 e.2.2 := by
    obtain ⟨_,ha,hb⟩ := mem_filter.mp (vu he)
    exact ⟨(mem_filter.mp ha).2.2.2.2.2,(mem_filter.mp hb).2.2.2.2.2⟩
  obtain ⟨u,weights,coherent⟩ := GeomShort.rectangle_weights V t g h
    a.1 a.2 b.1 b.2 color roles (fun e he => (marked e (vt he)).2.2.2.2.2) eqns
  let u' (x : ℝ²) : ℝˣ := if hx : x∈W then u ⟨x,hx⟩ else 1
  have ue (x : W) : u' (x:ℝ²)=u x := by simp [u',x.property]
  refine ⟨V,GeomMark.subfamily disj vt,?_,inj.mono vt,?_,u',t,?_,?_⟩
  · have bounds : δ*(W.card : ℝ)^2 ≤ U.card := by
      rw [Fintype.card_coe] at frequent
      convert frequent using 1
      congr 2
      ext e
      simp only [U,mem_filter]
    have rate : (U.card : ℝ)≤27*(V.card : ℝ) := by exact_mod_cast kept
    linarith
  · intro e he
    obtain ⟨xy,xz,yz,hl,_⟩ := marked e (vt he)
    exact ⟨xy,xz,yz,hl⟩
  · intro e he
    exact ⟨(marked e (vt he)).2.2.2.2.1,by simpa only [ue] using weights e he⟩
  · intro e he f hf xeq
    simpa only [ue] using coherent e he f hf xeq

/-- The geometric estimates also follow from the original assertion. In the
second one the new marking stays on the input marking's selected lines. -/
theorem equivalent_bounds : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R3.H3 ↔ H1 ∧ H2 := by
  classical
  constructor
  · intro parent
    constructor
    · intro C η hη
      obtain ⟨δ,hδ,N,run⟩ := parent_joint parent C η hη
      refine ⟨δ,hδ,max 1 N,?_⟩
      intro W B A size h5 sub small dense data
      let _ : Nonempty W := (card_pos.mp (by omega : 0<W.card)).to_subtype
      obtain ⟨T,t,g,h,mark,mass⟩ := run W B A (by omega) h5 sub small dense data
      refine ⟨T,t,g,h,mark,?_⟩
      rw [← Fintype.card_coe W] at mass ⊢
      exact GeomAverage.first_of_pair T _ _ δ mass
    · intro C μ hμ
      obtain ⟨δ,hδ,N,run⟩ := parent_joint parent C μ hμ
      refine ⟨δ,hδ,max 1 N,?_⟩
      intro W B A size h5 sub small data
      dsimp only
      intro T₀ t₀ g₀ h₀ mark₀ firstMass
      let _ : Nonempty W := (card_pos.mp (by omega : 0<W.card)).to_subtype
      let l (e : W×W×W) := line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]
      let A₀ := T₀.image l
      have smaller : A₀⊆A := by
        intro L hl
        obtain ⟨e,he,rfl⟩ := mem_image.mp hl
        exact (mark₀.2.2 e he).2.2.2.1
      have sized : μ*(W.card : ℝ)^2 ≤ A₀.card := by
        have hc : A₀.card=T₀.card := card_image_of_injOn mark₀.2.1
        rw [hc,← Fintype.card_coe W]
        apply GeomAverage.size_of_first T₀ _ μ
        simpa only [Fintype.card_coe] using firstMass
      obtain ⟨T,t,g,h,⟨disj,inj,marked⟩,mass⟩ :=
        run W B A₀ (by omega) h5 sub small sized (fun L hL => data L (smaller hL))
      refine ⟨T,t,g,h,⟨disj,inj,?_⟩,?_,mass⟩
      · intro e he
        obtain ⟨xy,xz,yz,hl,aff,gain⟩ := marked e he
        exact ⟨xy,xz,yz,smaller hl,aff,gain⟩
      · intro L hL
        obtain ⟨e,he,rfl⟩ := mem_image.mp hL
        exact (marked e he).2.2.2.1
  · rintro ⟨h1,h2⟩
    exact main h1 h2


end OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R3_H3_R1
