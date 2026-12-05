import OMAReductions.R_Erdos101_erdos_101_R22
import Mathlib.Tactic

-- Reduction Erdos101.erdos_101.R22.H2.R4 of step Erdos101.erdos_101.R22.H2
-- Credit: @JustinFleenor

/-!
# Abscissa-Injective Horizontal Shear and Cartesian Slope-Intercept Melchior Graph Reduction

Reduces `OMA.R_Erdos101_erdos_101_R22.H2` (subquadratic sparsity `t₄(S) < ε |S|²` for `0 < ε < 1 / 14`
on five-free planar sets `S : Finset ℝ²` equipped with the `(t₂, t₃, t₄)` pair-partition identity
and Melchior's inequality `3 + t₄(S) ≤ t₂(S)`) from abstract `AffineSubspace ℝ ℝ²` geometry to
explicit Cartesian slope-intercept graphs `u.2 = m * u.1 + b` on an abscissa-injective point set
`P ⊆ ℝ × ℝ` (`∀ u ∈ P, ∀ v ∈ P, u ≠ v → u.1 ≠ v.1`):

Unconditionally proved below:
1. `shear_inj` and `exists_shear_abscissa_inj`: for every finite `S : Finset ℝ²`, avoiding the
   finitely many ratios `(q 0 - p 0) / (p 1 - q 1)` (`p 1 ≠ q 1`) produces a horizontal shear
   `f_c(p) = (p 0 + c * p 1, p 1)` mapping `S` bijectively onto `P ⊆ ℝ × ℝ` (`P.card = S.card`)
   with pairwise distinct first coordinates (`u.1 ≠ v.1` for all `u ≠ v` in `P`).
2. `shear_mem_line_iff_graph`: whenever `p 0 + c * p 1 ≠ q 0 + c * q 1`, membership `x ∈ line[ℝ, p, q]`
   is equivalent to the explicit Cartesian linear equation
   `x 1 = m * (x 0 + c * x 1) + b` with `m = (q 1 - p 1) / ((q 0 + c * q 1) - (p 0 + c * p 1))`.

This splits `R22.H2` into:
- `H1`: exact cardinality transfer from `linesWithPointsFor 2 S` and `linesWithPointsFor 4 S` to
  disjoint slope-intercept parameter sets `L₂, L₄ : Finset (ℝ × ℝ)` on `P = S.image f_c`.
- `H2`: unique two-point graph determination (`l1 = l2`) and star degree cap `3 * deg_{L₄}(u) ≤ |P| - 1`
  on abscissa-injective Cartesian point sets.
- `H3`: subquadratic sparsity `|L₄| < ε |P|²` (`0 < ε < 1 / 14`) for abscissa-injective Cartesian
  slope-intercept graph systems equipped with Melchior's ordinary-graph bound `3 + |L₄| ≤ |L₂|` and
  pair budget `2 * |L₂| + 12 * |L₄| ≤ |P| * (|P| - 1)`.
-/

namespace OMA.R_Erdos101_erdos_101_R22_H2_R4

open EuclideanGeometry
open scoped Classical

/-- Exact transfer of `2`-point and `4`-point spanned lines of `S` to disjoint Cartesian
slope-intercept families `L₂, L₄ ⊆ ℝ × ℝ` under an abscissa-injective horizontal shear. -/
def H1 : Prop :=
  ∀ (S : Finset ℝ²) (c : ℝ),
    NonCollinearFor 5 (S : Set ℝ²) →
    (∀ p ∈ S, ∀ q ∈ S, p ≠ q → p 0 + c * p 1 ≠ q 0 + c * q 1) →
    let P : Finset (ℝ × ℝ) := S.image (fun p => (p 0 + c * p 1, p 1))
    ∃ L₂ L₄ : Finset (ℝ × ℝ),
      Disjoint L₂ L₄ ∧
      L₂.card = (linesWithPointsFor 2 (S : Set ℝ²)).ncard ∧
      L₄.card = (linesWithPointsFor 4 (S : Set ℝ²)).ncard ∧
      (∀ m b : ℝ, (P.filter (fun u => u.2 = m * u.1 + b)).card ≤ 4) ∧
      (∀ l ∈ L₂, (P.filter (fun u => u.2 = l.1 * u.1 + l.2)).card = 2) ∧
      (∀ l ∈ L₄, (P.filter (fun u => u.2 = l.1 * u.1 + l.2)).card = 4)

/-- Unique two-point slope-intercept determination and pointwise `4`-graph star degree cap on
abscissa-injective Cartesian point sets `P ⊆ ℝ × ℝ`. -/
def H2 : Prop :=
  ∀ P L₄ : Finset (ℝ × ℝ),
    (∀ u ∈ P, ∀ v ∈ P, u ≠ v → u.1 ≠ v.1) →
    (∀ l ∈ L₄, (P.filter (fun u => u.2 = l.1 * u.1 + l.2)).card = 4) →
    (∀ u ∈ P, ∀ v ∈ P, u ≠ v →
      ∀ l1 ∈ L₄, ∀ l2 ∈ L₄,
        u.2 = l1.1 * u.1 + l1.2 → v.2 = l1.1 * v.1 + l1.2 →
        u.2 = l2.1 * u.1 + l2.2 → v.2 = l2.1 * v.1 + l2.2 → l1 = l2) ∧
    (∀ u ∈ P, 3 * (L₄.filter (fun l => u.2 = l.1 * u.1 + l.2)).card ≤ P.card - 1)

/-- Cartesian abscissa-injective slope-intercept graph core with Melchior ordinary-graph balance. -/
def H3 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 / 14 → ∃ N : ℕ, ∀ P L₂ L₄ : Finset (ℝ × ℝ),
    N ≤ P.card →
    (∀ u ∈ P, ∀ v ∈ P, u ≠ v → u.1 ≠ v.1) →
    Disjoint L₂ L₄ →
    (∀ m b : ℝ, (P.filter (fun u => u.2 = m * u.1 + b)).card ≤ 4) →
    (∀ l ∈ L₂, (P.filter (fun u => u.2 = l.1 * u.1 + l.2)).card = 2) →
    (∀ l ∈ L₄, (P.filter (fun u => u.2 = l.1 * u.1 + l.2)).card = 4) →
    (∀ u ∈ P, ∀ v ∈ P, u ≠ v →
      ∀ l1 ∈ L₄, ∀ l2 ∈ L₄,
        u.2 = l1.1 * u.1 + l1.2 → v.2 = l1.1 * v.1 + l1.2 →
        u.2 = l2.1 * u.1 + l2.2 → v.2 = l2.1 * v.1 + l2.2 → l1 = l2) →
    (∀ u ∈ P, 3 * (L₄.filter (fun l => u.2 = l.1 * u.1 + l.2)).card ≤ P.card - 1) →
    3 + L₄.card ≤ L₂.card →
    2 * L₂.card + 12 * L₄.card ≤ P.card * (P.card - 1) →
    (L₄.card : ℝ) < ε * (P.card : ℝ) ^ 2

/-- Every horizontal shear `p ↦ (p 0 + c * p 1, p 1)` is globally injective on `ℝ²`. -/
theorem shear_inj (c : ℝ) : Function.Injective (fun p : ℝ² => (p 0 + c * p 1, p 1)) := by
  intro p q heq
  have h0 : p 0 + c * p 1 = q 0 + c * q 1 := congrArg Prod.fst heq
  have h1 : p 1 = q 1 := congrArg Prod.snd heq
  rw [h1] at h0
  have hp0 : p 0 = q 0 := by linarith
  ext i
  fin_cases i
  · exact hp0
  · exact h1

/-- Every finite set `S : Finset ℝ²` admits a real shear parameter `c` making sheared first
coordinates pairwise distinct across `S`. -/
theorem exists_shear_abscissa_inj (S : Finset ℝ²) :
    ∃ c : ℝ, ∀ p ∈ S, ∀ q ∈ S, p ≠ q → p 0 + c * p 1 ≠ q 0 + c * q 1 := by
  let Bad : Finset ℝ :=
    ((S ×ˢ S).filter (fun pq => pq.1 1 ≠ pq.2 1)).image
      (fun pq => (pq.2 0 - pq.1 0) / (pq.1 1 - pq.2 1))
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset Bad
  refine ⟨c, fun p hp q hq hpq heq => ?_⟩
  by_cases h1 : p 1 = q 1
  · rw [h1] at heq
    have h0 : p 0 = q 0 := by linarith
    apply hpq
    ext i
    fin_cases i
    · exact h0
    · exact h1
  · apply hc
    refine Finset.mem_image.mpr
      ⟨(p, q), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hq⟩, h1⟩, ?_⟩
    have hsub : p 1 - q 1 ≠ 0 := sub_ne_zero.mpr h1
    field_simp [hsub]
    linarith

/-- Exact equivalence between affine-line membership `x ∈ line[ℝ, p, q]` and the sheared
slope-intercept equation whenever `p 0 + c * p 1 ≠ q 0 + c * q 1`. -/
theorem shear_mem_line_iff_graph {c : ℝ} {p q x : ℝ²}
    (habsc : p 0 + c * p 1 ≠ q 0 + c * q 1) :
    let xp := p 0 + c * p 1
    let xq := q 0 + c * q 1
    let m := (q 1 - p 1) / (xq - xp)
    let b := p 1 - m * xp
    x ∈ line[ℝ, p, q] ↔ x 1 = m * (x 0 + c * x 1) + b := by
  intro xp xq m b
  have hsub : xq - xp ≠ 0 := sub_ne_zero.mpr habsc.symm
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t, rfl⟩
    have h0 : (AffineMap.lineMap p q t) 0 = (1 - t) * p 0 + t * q 0 := by
      simp [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub]
      ring
    have h1 : (AffineMap.lineMap p q t) 1 = (1 - t) * p 1 + t * q 1 := by
      simp [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub]
      ring
    have hx_absc : (AffineMap.lineMap p q t) 0 + c * (AffineMap.lineMap p q t) 1 =
        xp + t * (xq - xp) := by
      rw [h0, h1]
      dsimp only [xp, xq]
      ring
    rw [hx_absc, h1]
    dsimp only [m, b]
    field_simp [hsub]
    ring
  · intro hgraph
    let xx : ℝ := x 0 + c * x 1
    let t : ℝ := (xx - xp) / (xq - xp)
    refine ⟨t, ?_⟩
    have h1 : (AffineMap.lineMap p q t) 1 = x 1 := by
      have hl1 : (AffineMap.lineMap p q t) 1 = (1 - t) * p 1 + t * q 1 := by
        simp [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub]
        ring
      rw [hl1]
      have hgx : x 1 = m * xx + b := hgraph
      rw [hgx]
      dsimp only [t, m, b]
      field_simp [hsub]
      ring
    have hcomb : (AffineMap.lineMap p q t) 0 + c * (AffineMap.lineMap p q t) 1 =
        x 0 + c * x 1 := by
      have hl0 : (AffineMap.lineMap p q t) 0 = (1 - t) * p 0 + t * q 0 := by
        simp [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub]
        ring
      have hl1 : (AffineMap.lineMap p q t) 1 = (1 - t) * p 1 + t * q 1 := by
        simp [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub]
        ring
      have hlin : (1 - t) * p 0 + t * q 0 + c * ((1 - t) * p 1 + t * q 1) =
          (1 - t) * xp + t * xq := by
        dsimp only [xp, xq]
        ring
      rw [hl0, hl1, hlin]
      change (1 - t) * xp + t * xq = xx
      dsimp only [t]
      field_simp [hsub]
      ring
    rw [h1] at hcomb
    have h0 : (AffineMap.lineMap p q t) 0 = x 0 := by linarith
    ext i
    fin_cases i
    · exact h0
    · exact h1

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R22.H2 := by
  intro h1 h2 h3 ε hε hε14
  obtain ⟨N, hsparse⟩ := h3 ε hε hε14
  refine ⟨N, fun S hN h5 hpart hmelch => ?_⟩
  obtain ⟨c, habsc⟩ := exists_shear_abscissa_inj S
  let fc : ℝ² → ℝ × ℝ := fun p => (p 0 + c * p 1, p 1)
  let P : Finset (ℝ × ℝ) := S.image fc
  have hPcard : P.card = S.card := Finset.card_image_of_injective S (shear_inj c)
  have hP_absc : ∀ u ∈ P, ∀ v ∈ P, u ≠ v → u.1 ≠ v.1 := by
    intro u hu v hv huv
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hv
    have hpq : p ≠ q := fun h => huv (h ▸ rfl)
    exact habsc p hp q hq hpq
  obtain ⟨L₂, L₄, hdisj, hL2_card, hL4_card, hcap4, hL2_two, hL4_four⟩ := h1 S c h5 habsc
  obtain ⟨huniq, hstar⟩ := h2 P L₄ hP_absc hL4_four
  have hmelch' : 3 + L₄.card ≤ L₂.card := by
    rw [hL4_card, hL2_card]
    exact hmelch
  have hpair_le : 2 * L₂.card + 12 * L₄.card ≤ P.card * (P.card - 1) := by
    rw [hL2_card, hL4_card, hPcard]
    omega
  have hlt := hsparse P L₂ L₄ (hPcard.symm ▸ hN) hP_absc hdisj hcap4 hL2_two hL4_four
    huniq hstar hmelch' hpair_le
  rwa [hL4_card, hPcard] at hlt

end OMA.R_Erdos101_erdos_101_R22_H2_R4
