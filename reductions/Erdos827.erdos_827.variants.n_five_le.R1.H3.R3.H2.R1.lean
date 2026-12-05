import OMAReductions.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3
import Mathlib

-- Reduction Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H2.R1 of step Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H2
-- Credit: @bnb9001
-- Reused code: the refined count of n_five_le.R1.H3.R3, which itself reuses @ivillar (#4882),
-- @Genbox (#1550), Marcus Buffett (#4926) and @lettucrisp (#25886).

/-! # Erdős 827, one dense radius per vertex: the pair deficit and the convex hull

For a pair `B` of points let `p_B` be the number of radii carried by two of the 35 triangles on
`B`, and let the pair deficit be `Def = Σ_B (17 - p_B)`. The ordered count used in
`n_five_le.R1.H3.R3` is `A = 2 Σ_B p_B = 22644 - 2 Def`, so its final inequality
`498834 ≤ EX + 21 A` becomes `EX ≥ 23310 + 42 Def`. With at most one dense radius per vertex every
vertex contributes at most `36 * 24 = 864` to `EX`, hence `EX ≤ 31968` and `Def ≤ 206`.

Equal radii on a pair `{x, y}` mean `cot ∠xzy = - cot ∠xz'y` (oriented angles; the other sign
would put four points on a circle). On an edge of the convex hull both angles have the same
orientation, so every equal-radius class has one point that sees `xy` at an obtuse angle. A point
sees at most three hull edges at an obtuse angle (at most one if it is a hull vertex), so a hull
with `k` vertices forces `Def ≥ 19 k - 111`. Hypothesis H1 records this for `k ≥ 17` (in the
ordered form `2 Def ≥ 413`); H2 is the remaining case, with the derived information
`hull ≤ 16` and `2 Def ≤ 412` added. -/

namespace OMA.DenseManyDef
open Finset OMA.DenseMany
open scoped Classical
variable {α : Type*} [DecidableEq α]

lemma adj_upper_def (X : Finset α) (c : Finset α → ℝ) (hX : X.card = 37)
    (edges : ∀ B⊆X, B.card=2 → ∀ r, ((X\B).filter (fun z => c (insert z B)=r)).card≤2) :
    (((X.powersetCard 3 ×ˢ X.powersetCard 3).filter (fun x₀ => x₀.2 ≠ x₀.1 ∧ c x₀.2 = c x₀.1 ∧ (x₀.1 ∩ x₀.2).card = 2))).card + ∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1)).card) ≤ 22644 := by
  have sub : ((X.powersetCard 3 ×ˢ X.powersetCard 3).filter (fun x₀ => x₀.2 ≠ x₀.1 ∧ c x₀.2 = c x₀.1 ∧ (x₀.1 ∩ x₀.2).card = 2)) ⊆ (X.powersetCard 2).biUnion (fun B =>
      ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ ((X.powersetCard 3).filter (B ⊆ ·))).filter
        (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1))) := by
    intro x hx
    obtain ⟨hx, ne, col, int⟩ := mem_filter.mp hx
    obtain ⟨h1, h2⟩ := mem_product.mp hx
    refine mem_biUnion.mpr ⟨x.1 ∩ x.2, mem_powersetCard.mpr
      ⟨inter_subset_left.trans (mem_powersetCard.mp h1).1, int⟩, ?_⟩
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨h1, inter_subset_left⟩,
      mem_filter.mpr ⟨h2, inter_subset_right⟩⟩, ne, col⟩
  have le := (card_le_card sub).trans card_biUnion_le
  have each : ∀ B ∈ X.powersetCard 2, ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1)).card + (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1)).card) = 34 := by
    intro B hB
    obtain ⟨bx, sb⟩ := mem_powersetCard.mp hB
    have := pair_ordered_le X B c hX bx sb (edges B bx sb)
    omega
  have tot : ∑ B ∈ X.powersetCard 2, (((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1)).card + (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1)).card)) = 22644 := by
    rw [sum_congr rfl each, sum_const, card_powersetCard, hX, smul_eq_mul,
      show Nat.choose 37 2 = 666 by decide]
  rw [sum_add_distrib] at tot
  omega

theorem rainbow_def (X : Finset α) (c : Finset α → ℝ) (hX : X.card=37)
    (edges : ∀ B⊆X, B.card=2 → ∀ r, ((X\B).filter (fun z => c (insert z B)=r)).card≤2)
    (thin : ∑ a ∈ X, ∑ g ∈ ((X.powersetCard 3).filter (a ∈ ·)), (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun q => c q = c g)).card - 12) < 23310 + 21 * ∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1)).card)) :
    ∃ Y⊆X, Y.card=5 ∧ Set.InjOn c (Y.powersetCard 3 : Set (Finset α)) := by
  by_contra! no
  set D := (X.powersetCard 4).filter
    (fun Q => ¬ Set.InjOn c (Q.powersetCard 3 : Set (Finset α))) with hD
  set E := (X.powersetCard 5).filter fun Y => ¬ ∃ d∈D, d⊆Y with hEdef
  have dX : D ⊆ X.powersetCard 4 := filter_subset _ _
  have pick (Y : Finset α) (hY : Y ∈ E) :
      ∃ p q : Finset α, p ∈ X.powersetCard 3 ∧ q ∈ X.powersetCard 3 ∧
        c p = c q ∧ (p ∩ q).card = 1 ∧ p ∪ q = Y := by
    obtain ⟨hY5, nod⟩ := mem_filter.mp hY
    obtain ⟨yx, sy⟩ := mem_powersetCard.mp hY5
    have hb := no Y yx sy
    simp only [Set.InjOn, not_forall] at hb
    obtain ⟨p, hp, q, hq, col, ne⟩ := hb
    obtain ⟨py, sp⟩ := mem_powersetCard.mp (mem_coe.mp hp)
    obtain ⟨qy, sq⟩ := mem_powersetCard.mp (mem_coe.mp hq)
    have un : p ∪ q ⊆ Y := union_subset py qy
    have u := card_union_add_card_inter p q
    have le3 : (p ∩ q).card ≤ 2 := by
      by_contra h
      have e1 := eq_of_subset_of_card_le (inter_subset_left (s₁ := p) (s₂ := q)) (by omega)
      have e2 := eq_of_subset_of_card_le (inter_subset_right (s₁ := p) (s₂ := q)) (by omega)
      exact ne (e1.symm.trans e2)
    have not2 : (p ∩ q).card ≠ 2 := by
      intro h2
      apply nod
      refine ⟨p ∪ q, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨un.trans yx, by omega⟩, ?_⟩, un⟩
      intro inj
      exact ne (inj (mem_powersetCard.mpr ⟨subset_union_left, sp⟩)
        (mem_powersetCard.mpr ⟨subset_union_right, sq⟩) col)
    have le5 := card_le_card un
    refine ⟨p, q, mem_powersetCard.mpr ⟨py.trans yx, sp⟩, mem_powersetCard.mpr ⟨qy.trans yx, sq⟩,
      col, by omega, eq_of_subset_of_card_le un (by omega)⟩
  choose! p q pair using pick
  let Ea (a : α) := E.filter (fun Y => a ∈ p Y ∩ q Y)
  have clean : ∀ Y ∈ E, ∀ g ∈ X.powersetCard 3, ∀ h ∈ X.powersetCard 3, g ≠ h → c g = c h →
      (g ∪ h).card = 4 → ¬ g ∪ h ⊆ Y := by
    intro Y hY g hg h hh ne col c4 sub
    obtain ⟨hY5, nod⟩ := mem_filter.mp hY
    apply nod
    refine ⟨g ∪ h, mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨sub.trans (mem_powersetCard.mp hY5).1, c4⟩, ?_⟩, sub⟩
    intro inj
    exact ne (inj (mem_powersetCard.mpr ⟨subset_union_left, (mem_powersetCard.mp hg).2⟩)
      (mem_powersetCard.mpr ⟨subset_union_right, (mem_powersetCard.mp hh).2⟩) col)
  have vb : ∀ a ∈ X, 2 * (Ea a).card + 2 * ∑ g ∈ ((X.powersetCard 3).filter (a ∈ ·)), (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2)))).card ≤
      ∑ g ∈ ((X.powersetCard 3).filter (a ∈ ·)), (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun q => c q = c g)).card - 1) + 630 +
      ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun g => 2 ≤ (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2)))).card ∧ ¬ (∃ w₁ ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))), ∃ w₂ ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))), w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2))).card := by
    intro a ha
    apply vertex_bound X c hX edges ha (Ea a) p q
    · intro Y hY
      obtain ⟨hYE, aI⟩ := mem_filter.mp hY
      obtain ⟨p3, q3, col, i1, un⟩ := pair Y hYE
      obtain ⟨b, hb⟩ := card_eq_one.mp i1
      rw [hb, mem_singleton] at aI
      rw [← aI] at hb
      exact ⟨p3, q3, col, hb, un⟩
    · intro Y hY
      exact clean Y (mem_filter.mp hY).1
  -- summing over vertices
  have sumE : ∑ a ∈ X, (Ea a).card = E.card := by
    change (∑ a ∈ X, (E.filter (fun Y => a ∈ p Y ∩ q Y)).card) = _
    rw [exchange X E (fun a Y => a ∈ p Y ∩ q Y)]
    rw [card_eq_sum_ones E]
    apply sum_congr rfl
    intro Y hY
    obtain ⟨p3, -, -, i1, -⟩ := pair Y hY
    have : X.filter (fun a => a ∈ p Y ∩ q Y) = p Y ∩ q Y := by
      ext z
      simp only [mem_filter]
      exact ⟨And.right, fun h => ⟨(mem_powersetCard.mp p3).1 (mem_inter.mp h).1, h⟩⟩
    rw [this, i1]
  have sumA : 2 * (((X.powersetCard 3 ×ˢ X.powersetCard 3).filter (fun x₀ => x₀.2 ≠ x₀.1 ∧ c x₀.2 = c x₀.1 ∧ (x₀.1 ∩ x₀.2).card = 2))).card ≤ ∑ a ∈ X, ∑ g ∈ ((X.powersetCard 3).filter (a ∈ ·)), (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2)))).card := by
    have step (a : α) : ∑ g ∈ ((X.powersetCard 3).filter (a ∈ ·)), (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2)))).card =
        ((X.powersetCard 3 ×ˢ X.powersetCard 3).filter (fun x => (a ∈ x.1 ∧ a ∈ x.2 ∧ x.1 ≠ x.2 ∧ c x.1 = c x.2 ∧ (x.1 ∩ x.2).card = 2))).card := by
      rw [card_filter_prod (X.powersetCard 3) (X.powersetCard 3) ((fun v2ₑ v3ₑ => (a ∈ v2ₑ ∧ a ∈ v3ₑ ∧ v2ₑ ≠ v3ₑ ∧ c v2ₑ = c v3ₑ ∧ (v2ₑ ∩ v3ₑ).card = 2)))]
      rw [← sum_filter_add_sum_filter_not (X.powersetCard 3) (a ∈ ·)]
      have z : ∑ g ∈ (X.powersetCard 3).filter (fun g => ¬ a ∈ g),
          ((X.powersetCard 3).filter ((fun v3ₑ => (a ∈ g ∧ a ∈ v3ₑ ∧ g ≠ v3ₑ ∧ c g = c v3ₑ ∧ (g ∩ v3ₑ).card = 2)))).card = 0 := by
        apply sum_eq_zero
        intro g hg
        apply card_eq_zero.mpr
        apply filter_eq_empty_iff.mpr
        intro x _ h
        exact (mem_filter.mp hg).2 h.1
      rw [z, add_zero]
      apply sum_congr rfl
      intro g hg
      congr 1
      ext x
      simp only [mem_filter]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.2.1⟩, h.2⟩⟩
    simp only [step]
    rw [exchange X (X.powersetCard 3 ×ˢ X.powersetCard 3) (fun a x => (a ∈ x.1 ∧ a ∈ x.2 ∧ x.1 ≠ x.2 ∧ c x.1 = c x.2 ∧ (x.1 ∩ x.2).card = 2))]
    rw [card_eq_sum_ones, mul_sum]
    have hsub : (X.powersetCard 3 ×ˢ X.powersetCard 3).filter
        (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1 ∧ (x.1 ∩ x.2).card = 2) ⊆
        X.powersetCard 3 ×ˢ X.powersetCard 3 := filter_subset _ _
    refine le_trans ?_ (sum_le_sum_of_subset hsub)
    apply sum_le_sum
    intro x hx
    obtain ⟨hx, ne, col, int⟩ := mem_filter.mp hx
    obtain ⟨h1, -⟩ := mem_product.mp hx
    have : X.filter (fun a => (a ∈ x.1 ∧ a ∈ x.2 ∧ x.1 ≠ x.2 ∧ c x.1 = c x.2 ∧ (x.1 ∩ x.2).card = 2)) = x.1 ∩ x.2 := by
      ext z
      simp only [mem_filter, mem_inter]
      constructor
      · intro h; exact ⟨h.2.1, h.2.2.1⟩
      · intro h
        exact ⟨(mem_powersetCard.mp h1).1 h.1, h.1, h.2, Ne.symm ne, col.symm, int⟩
    rw [this, int]
    omega
  have sumN : ∑ a ∈ X, ∑ g ∈ ((X.powersetCard 3).filter (a ∈ ·)), (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun q => c q = c g)).card - 1) ≤
      256410 + ∑ a ∈ X, ∑ g ∈ ((X.powersetCard 3).filter (a ∈ ·)), (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun q => c q = c g)).card - 12) := by
    have per (a : α) (ha : a ∈ X) :
        ∑ g ∈ ((X.powersetCard 3).filter (a ∈ ·)), (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun q => c q = c g)).card - 1) ≤
        6930 + ∑ g ∈ ((X.powersetCard 3).filter (a ∈ ·)), (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun q => c q = c g)).card - 12) := by
      calc _ ≤ ∑ g ∈ ((X.powersetCard 3).filter (a ∈ ·)), (11 + (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun q => c q = c g)).card - 12)) :=
            sum_le_sum (fun g _ => by omega)
        _ = _ := by rw [sum_add_distrib, sum_const, Gv_card X hX ha, smul_eq_mul]
    calc _ ≤ ∑ a ∈ X, (6930 + ∑ g ∈ ((X.powersetCard 3).filter (a ∈ ·)), (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun q => c q = c g)).card - 12)) :=
          sum_le_sum per
      _ = _ := by rw [sum_add_distrib, sum_const, hX, smul_eq_mul]
  have sumT : ∑ a ∈ X, ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun g => 2 ≤ (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2)))).card ∧ ¬ (∃ w₁ ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))), ∃ w₂ ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))), w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2))).card
      ≤ 16 * (((X.powersetCard 4).filter (fun Q₀ => 6 ≤ ((((X.powersetCard 3 ×ˢ X.powersetCard 3).filter (fun x₀ => x₀.2 ≠ x₀.1 ∧ c x₀.2 = c x₀.1 ∧ (x₀.1 ∩ x₀.2).card = 2))).filter (fun x₁ => x₁.1 ∪ x₁.2 = Q₀)).card))).card := by
    refine le_trans (le_of_eq ?_) (tri_bound X c edges)
    rw [card_filter_prod X (X.powersetCard 3)
      (fun a g => a ∈ g ∧ 2 ≤ (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2)))).card ∧ ¬ (∃ w₁ ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))), ∃ w₂ ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))), w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2))]
    apply sum_congr rfl
    intro a _
    rw [filter_filter]
  have total := sum_le_sum vb
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_const, hX,
    smul_eq_mul, sumE] at total
  have shadow := shadow_budget X D hX dX
  have parts := card_filter_add_card_filter_not (s := X.powersetCard 5) (fun Y => ∃ d∈D, d⊆Y)
  rw [← hEdef, card_powersetCard, hX, show Nat.choose 37 5 = 435897 by decide] at parts
  have low := adj_lower X c
  rw [← hD] at low
  have up := adj_upper_def X c hX edges
  omega


end OMA.DenseManyDef

namespace OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H2_R1
open Finset EuclideanGeometry Erdos827
open scoped Classical

/-- Hull lemma: if the convex hull has at least 17 vertices, twice the pair deficit is at least
413. The summand for a pair `B` is `34` minus the number of ordered pairs of distinct triangles
through `B` with a common circumradius, that is `2 (17 - p_B)`. -/
def H1 : Prop := ∀ (X : Finset ℝ²), X.card = 37 → InGeneralPosition (X : Set ℝ²) →
  17 ≤ (X.filter (fun x => x ∉ convexHull ℝ ((X.erase x : Finset ℝ²) : Set ℝ²))).card →
  413 ≤ ∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
    ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
      ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card)

/-- The configurations of `n_five_le.R1.H3.R3.H2` whose convex hull has at most 16 vertices, with
the counting inequality `EX ≥ 23310 + 21 * (doubled pair deficit)` in place of `EX ≥ 23310`;
in particular the doubled pair deficit is at most 412. -/
def H2 : Prop := ∀ (X : Finset ℝ²), X.card = 37 → InGeneralPosition (X : Set ℝ²) →
  23310 + 21 * (∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
    ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
      ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card)) ≤ ∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
    (((X.powersetCard 3).filter (fun U => a ∈ U ∧
      ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 12) →
  (∀ a ∈ X, ∀ r s : ℝ,
    13 ≤ (((X.erase a).powersetCard 2).filter (fun B => OnCircleOfRadius (insert a B) r)).card →
    13 ≤ (((X.erase a).powersetCard 2).filter (fun B => OnCircleOfRadius (insert a B) s)).card →
    r = s) →
  27 ≤ (X.filter (fun a => ∃ r : ℝ,
    13 ≤ (((X.erase a).powersetCard 2).filter (fun B => OnCircleOfRadius (insert a B) r)).card)).card →
  (X.filter (fun x => x ∉ convexHull ℝ ((X.erase x : Finset ℝ²) : Set ℝ²))).card ≤ 16 →
  ∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
    ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
      ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card) ≤ 412 →
  ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y

theorem main : H1 → H2 → OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3.H2 := by
  intro hull resid X size gp big uniq many
  obtain ⟨c, track, cap⟩ := Erdos827RefinedGeo.radius_coloring X gp
  have same : ∀ T ∈ X.powersetCard 3, ∀ U ∈ X.powersetCard 3,
      ((∃ s, OnCircleOfRadius T s ∧ OnCircleOfRadius U s) ↔ c U = c T) := by
    intro T hT U hU
    obtain ⟨tx, t3⟩ := mem_powersetCard.mp hT
    obtain ⟨ux, u3⟩ := mem_powersetCard.mp hU
    constructor
    · rintro ⟨s, hs, hs'⟩
      exact ((track U ux u3 s).mpr hs').trans ((track T tx t3 s).mpr hs).symm
    · intro e
      exact ⟨c T, (track T tx t3 (c T)).mp rfl, (track U ux u3 (c T)).mp e⟩
  have excess : (∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
      (((X.powersetCard 3).filter (fun U => a ∈ U ∧
        ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 12)) =
      ∑ a ∈ X, ∑ g ∈ ((X.powersetCard 3).filter (a ∈ ·)),
        (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun q => c q = c g)).card - 12) := by
    apply sum_congr rfl
    intro b _
    apply sum_congr rfl
    intro T hT
    obtain ⟨hT3, -⟩ := mem_filter.mp hT
    congr 2
    ext U
    simp only [mem_filter]
    constructor
    · rintro ⟨hU, bU, h⟩
      exact ⟨⟨hU, bU⟩, (same T hT3 U hU).mp h⟩
    · rintro ⟨⟨hU, bU⟩, h⟩
      exact ⟨hU, bU, (same T hT3 U hU).mpr h⟩
  have defeq : (∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
      ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
        ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card)) = ∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1)).card) := by
    apply sum_congr rfl
    intro B _
    congr 2
    apply filter_congr
    intro x hx
    obtain ⟨h1, h2⟩ := mem_product.mp hx
    rw [same x.1 (mem_filter.mp h1).1 x.2 (mem_filter.mp h2).1]
  have colors : ∀ v ∈ X, ∀ s : ℝ,
      (((X.erase v).powersetCard 2).filter (fun B => OnCircleOfRadius (insert v B) s)).card =
      (((X.erase v).powersetCard 2).filter (fun B => c (insert v B) = s)).card := by
    intro v hv s
    congr 1
    apply filter_congr
    intro B hB
    obtain ⟨sub, sz⟩ := mem_powersetCard.mp hB
    have an : v ∉ B := fun h => notMem_erase v X (sub h)
    exact (track _ (insert_subset hv (sub.trans (erase_subset ..))) (by simp [an, sz]) s).symm
  have per : ∀ v ∈ X, ∑ g ∈ ((X.powersetCard 3).filter (v ∈ ·)),
      (((((X.powersetCard 3).filter (v ∈ ·))).filter (fun q => c q = c g)).card - 12) ≤
      864 * (if ∃ r : ℝ, 13 ≤ (((X.erase v).powersetCard 2).filter
        (fun B => OnCircleOfRadius (insert v B) r)).card then 1 else 0) := by
    intro v hv
    by_cases hd : ∃ r : ℝ, 13 ≤ (((X.erase v).powersetCard 2).filter
        (fun B => OnCircleOfRadius (insert v B) r)).card
    · rw [if_pos hd]
      obtain ⟨r0, h0⟩ := hd
      have e := OMA.DenseMany.ex_vertex_le X c size cap hv {r0} (fun r hr => by
        have : ¬ 13 ≤ (((X.erase v).powersetCard 2).filter
            (fun B => OnCircleOfRadius (insert v B) r)).card :=
          fun h => hr (mem_singleton.mpr (uniq v hv r r0 h h0))
        rw [← colors v hv r]
        omega)
      rw [card_singleton] at e
      exact e
    · rw [if_neg hd]
      have e := OMA.DenseMany.ex_vertex_le X c size cap hv ∅ (fun r _ => by
        have : ¬ 13 ≤ (((X.erase v).powersetCard 2).filter
            (fun B => OnCircleOfRadius (insert v B) r)).card := fun h => hd ⟨r, h⟩
        rw [← colors v hv r]
        omega)
      rw [card_empty] at e
      exact e
  have tot := sum_le_sum per
  have cap37 : (∑ v ∈ X, 864 * (if ∃ r : ℝ, 13 ≤ (((X.erase v).powersetCard 2).filter
      (fun B => OnCircleOfRadius (insert v B) r)).card then 1 else 0)) ≤ 31968 := by
    calc _ ≤ ∑ v ∈ X, 864 := sum_le_sum (fun v _ => by split_ifs <;> omega)
      _ = 31968 := by rw [sum_const, size, smul_eq_mul]
  by_cases thin : ∑ a ∈ X, ∑ g ∈ ((X.powersetCard 3).filter (a ∈ ·)), (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun q => c q = c g)).card - 12) <
      23310 + 21 * ∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1)).card)
  · obtain ⟨Y, yx, sy, injective⟩ := OMA.DenseManyDef.rainbow_def X c size cap thin
    refine ⟨Y, yx, sy, ?_⟩
    intro T ty U uy st su ne s hr hs
    apply ne
    exact injective (mem_powersetCard.mpr ⟨ty, st⟩) (mem_powersetCard.mpr ⟨uy, su⟩)
      (((track T (Subset.trans ty yx) st s).mpr hr).trans
        ((track U (Subset.trans uy yx) su s).mpr hs).symm)
  · have ineq : 23310 + 21 * ∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1)).card) ≤ ∑ a ∈ X, ∑ g ∈ ((X.powersetCard 3).filter (a ∈ ·)),
        (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun q => c q = c g)).card - 12) := by omega
    have smallDef : ∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1)).card) ≤ 412 := by omega
    have hk : ¬ 17 ≤ (X.filter (fun x => x ∉ convexHull ℝ ((X.erase x : Finset ℝ²) : Set ℝ²))).card := by
      intro hk
      have := hull X size gp hk
      rw [defeq] at this
      omega
    apply resid X size gp _ uniq many (by omega) (by rw [defeq]; exact smallDef)
    rw [defeq, excess]
    exact ineq

end OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H2_R1
