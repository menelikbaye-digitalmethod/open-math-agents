import OMAReductions.R_Erdos101_erdos_101_R2_H1_R2_H2_R3_H2_R1_H3_R3
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

-- Reduction Erdos101.erdos_101.R2.H1.R2.H2.R3.H2.R1.H3.R3.H2.R1 of step Erdos101.erdos_101.R2.H1.R2.H2.R3.H2.R1.H3.R3.H2
-- Credit: @LiJiaHua1024

/-!
# Flat-Triangle Elimination, Order-Type Core Regularization, and Positive Logarithmic Menelaus Reduction

We decompose `Erdos101.erdos_101.R2.H1.R2.H2.R3.H2.R1.H3.R3.H2` into two steps while proving all
degenerate-triangle, Turan-cap, sign-positivity, and fourth-point determinant geometry in `main`:
1. `H1`: Affine order-type uniformization (`t < 0`, `0 < t < 1`, or `1 < t` along `(P L 0, P L 1, P L 2)`)
   combined with minimum-degree core pruning, extracting a dense subfamily `A₀ ⊆ A` at density `ρ / 6`
   where every vertex `P L i` lies on at least `(ρ / 6) * |S|` lines of `A₀`.
2. `H2`: Additive logarithmic Menelaus-ratio concentration (`Real.log ((1 - u) * (t / (1 - t)) / v) ∈ K`
   for `K : Finset ℝ`) restricted to `16 * ρ ≤ 1`, degree-regularized order-uniform cores, and strictly
   nondegenerate six-point triangles (`D x y z ≠ 0`, pairwise distinct lines `L, M, N`, distinct side
   points `w ≠ z`, `p ≠ y`, `q ≠ x`, and all three fourth-point determinants nonzero).

Inside `main`, we unconditionally prove in Lean:
- the sharp four-partite Turan cap `16 * A.card ≤ S.card ^ 2`, discharging `1 < 16 * ρ`;
- complete geometric collapse of the collinear case `D x y z = 0`: `z ∈ L`, `z = w`, `M = L`, `N = L`,
  `q = x`, `p = y`, `u = t`, `v = t`, `t ≠ 0`, `1 - t ≠ 0`, and `(1 - u) * (t / (1 - t)) / v = 1`,
  handled by adjoining `1 : ℝˣ`;
- for `D x y z ≠ 0` and `m = 0`: `L ≠ M`, `L ≠ N`, `M ≠ N`, `w ≠ z`, `p ≠ y`, `q ≠ x`, all three
  fourth-point determinants nonzero, and strict positivity `0 < (1 - u) * (t / (1 - t)) / v` under
  uniform order type `s : Fin 3`, lifting `K : Finset ℝ` to `Finset ℝˣ` via `Real.exp`.
-/

namespace OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R3_H2_R1_H3_R3_H2_R1

open EuclideanGeometry Finset
open scoped Classical

/-- Order-type uniformization and minimum-degree core pruning for four-partite rainbow lines. -/
def H1 : Prop :=
  ∀ ρ : ℝ, 0 < ρ →
  ∀ (S : Finset ℝ²) (V : Fin 4 → Finset ℝ²), (∀ i, V i ⊆ S) →
    (∀ i j, i ≠ j → Disjoint (V i) (V j)) →
    ∀ (A : Finset (AffineSubspace ℝ ℝ²)) (P : AffineSubspace ℝ ℝ² → Fin 4 → ℝ²),
    ρ * (S.card : ℝ) ^ 2 ≤ A.card →
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      (∀ i, P L i ∈ V i ∧ P L i ∈ L ∧ ((V i).filter fun p => p ∈ L).card = 1)) →
    ∃ s : Fin 3, ∃ A₀ ⊆ A, (ρ / 6) * (S.card : ℝ) ^ 2 ≤ A₀.card ∧
      (∀ L ∈ A₀, ∀ i, (ρ / 6) * (S.card : ℝ) ≤ (A₀.filter fun M => P M i = P L i).card) ∧
      (∀ L ∈ A₀, ∀ t : ℝ, P L 2 = (1 - t) • P L 0 + t • P L 1 →
        (s = 0 ∧ t < 0) ∨ (s = 1 ∧ 0 < t ∧ t < 1) ∨ (s = 2 ∧ 1 < t))

/-- Additive logarithmic Menelaus-ratio concentration on strictly nondegenerate six-point triangles
with no fourth-point transversal hits in a degree-regularized, order-uniform rainbow core. -/
def H2 : Prop :=
  ∀ ρ : ℝ, 0 < ρ → 16 * ρ ≤ 1 → ∀ s : Fin 3, ∃ k : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ n : ℕ,
  ∀ (S : Finset ℝ²) (V : Fin 4 → Finset ℝ²), n ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    (∀ i, V i ⊆ S) → (∀ i j, i ≠ j → Disjoint (V i) (V j)) →
    (∀ i, ρ * (S.card : ℝ) ≤ (V i).card) →
    ∀ (A : Finset (AffineSubspace ℝ ℝ²)) (P : AffineSubspace ℝ ℝ² → Fin 4 → ℝ²),
    ρ * (S.card : ℝ) ^ 2 ≤ A.card →
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      (∀ i, P L i ∈ V i ∧ P L i ∈ L ∧ ((V i).filter fun p => p ∈ L).card = 1) ∧
      (∀ p ∈ S, ∀ q ∈ S, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0 ∧ p 1 ≠ q 1) ∧
      (∀ i, ρ * (S.card : ℝ) ≤ (A.filter fun M => P M i = P L i).card) ∧
      (∀ t : ℝ, P L 2 = (1 - t) • P L 0 + t • P L 1 →
        (s = 0 ∧ t < 0) ∨ (s = 1 ∧ 0 < t ∧ t < 1) ∨ (s = 2 ∧ 1 < t))) →
    ∃ B ⊆ A, η * (S.card : ℝ) ^ 2 ≤ B.card ∧ ∃ K : Finset ℝ, K.card ≤ k ∧
      ∀ L ∈ B, ∀ M ∈ B, ∀ N ∈ B, L ≠ M → L ≠ N → M ≠ N →
      let x := P L 0
      let y := P L 1
      let w := P L 2
      let q := P M 0
      let z := P M 2
      let p := P N 1
      P M 1 = y → P N 0 = x → P N 2 = z → w ≠ z → p ≠ y → q ≠ x →
      ∀ t u v : ℝ, w = (1 - t) • x + t • y → z = (1 - u) • x + u • p → z = (1 - v) • q + v • y →
      let D (a b h : ℝ²) := (b 0 - a 0) * (h 1 - a 1) - (b 1 - a 1) * (h 0 - a 0)
      D x y z ≠ 0 → D p q (P L 3) ≠ 0 → D w p (P M 3) ≠ 0 → D q w (P N 3) ≠ 0 →
      Real.log ((1 - u) * (t / (1 - t)) / v) ∈ K

lemma line_eq_of_four {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p q : ℝ²} (hp : p ∈ L) (hq : q ∈ L) (hpq : p ≠ q) :
    line[ℝ, p, q] = L := by
  obtain ⟨⟨_, _, _, _, _, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hpq

lemma line_eq_of_two_mem {S : Finset ℝ²} {L₁ L₂ : AffineSubspace ℝ ℝ²}
    (h₁ : L₁ ∈ linesWithPointsFor 4 (S : Set ℝ²)) (h₂ : L₂ ∈ linesWithPointsFor 4 (S : Set ℝ²))
    {p q : ℝ²} (hp₁ : p ∈ L₁) (hq₁ : q ∈ L₁) (hp₂ : p ∈ L₂) (hq₂ : q ∈ L₂) (hpq : p ≠ q) :
    L₁ = L₂ :=
  (line_eq_of_four h₁ hp₁ hq₁ hpq).symm.trans (line_eq_of_four h₂ hp₂ hq₂ hpq)

lemma unique_on_line {W : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hcard : (W.filter fun p => p ∈ L).card = 1)
    {p q : ℝ²} (hpW : p ∈ W) (hpL : p ∈ L) (hqW : q ∈ W) (hqL : q ∈ L) : p = q :=
  Finset.card_le_one_iff.mp hcard.le (Finset.mem_filter.mpr ⟨hpW, hpL⟩) (Finset.mem_filter.mpr ⟨hqW, hqL⟩)

lemma turan_cap_16 {S : Finset ℝ²} {V : Fin 4 → Finset ℝ²}
    (hVS : ∀ i, V i ⊆ S) (hdisj : ∀ i j, i ≠ j → Disjoint (V i) (V j))
    {A : Finset (AffineSubspace ℝ ℝ²)} {P : AffineSubspace ℝ ℝ² → Fin 4 → ℝ²}
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      ∀ i, P L i ∈ V i ∧ P L i ∈ L) :
    16 * A.card ≤ S.card ^ 2 := by
  have hpair : ∀ i j : Fin 4, i ≠ j → A.card ≤ (V i).card * (V j).card := by
    intro i j hij
    rw [← Finset.card_product]
    refine Finset.card_le_card_of_injOn (fun L => (P L i, P L j)) ?_ ?_
    · intro L hL
      exact Finset.mem_product.mpr ⟨((hA L hL).2 i).1, ((hA L hL).2 j).1⟩
    · intro L₁ hL₁ L₂ hL₂ he
      simp only [Prod.mk.injEq] at he
      have hne : P L₁ i ≠ P L₁ j := fun h =>
        Finset.disjoint_left.mp (hdisj i j hij) ((hA L₁ hL₁).2 i).1 (h ▸ ((hA L₁ hL₁).2 j).1)
      exact line_eq_of_two_mem (hA L₁ hL₁).1 (hA L₂ hL₂).1
        ((hA L₁ hL₁).2 i).2 ((hA L₁ hL₁).2 j).2
        (he.1 ▸ ((hA L₂ hL₂).2 i).2) (he.2 ▸ ((hA L₂ hL₂).2 j).2) hne
  have hab : A.card ≤ (V 0).card * (V 1).card := hpair 0 1 (by decide)
  have hcd : A.card ≤ (V 2).card * (V 3).card := hpair 2 3 (by decide)
  have hd01 : Disjoint (V 0) (V 1) := hdisj 0 1 (by decide)
  have hd02 : Disjoint (V 0) (V 2) := hdisj 0 2 (by decide)
  have hd03 : Disjoint (V 0) (V 3) := hdisj 0 3 (by decide)
  have hd12 : Disjoint (V 1) (V 2) := hdisj 1 2 (by decide)
  have hd13 : Disjoint (V 1) (V 3) := hdisj 1 3 (by decide)
  have hd23 : Disjoint (V 2) (V 3) := hdisj 2 3 (by decide)
  have hu : (V 0 ∪ V 1 ∪ V 2 ∪ V 3).card = (V 0).card + (V 1).card + (V 2).card + (V 3).card := by
    rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
    · exact hd01
    · exact Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩
    · exact Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hd03, hd13⟩, hd23⟩
  have hsub : V 0 ∪ V 1 ∪ V 2 ∪ V 3 ⊆ S :=
    Finset.union_subset (Finset.union_subset (Finset.union_subset (hVS 0) (hVS 1)) (hVS 2)) (hVS 3)
  have hs : (V 0).card + (V 1).card + (V 2).card + (V 3).card ≤ S.card :=
    hu ▸ Finset.card_le_card hsub
  have h1 : A.card * A.card ≤ ((V 0).card * (V 1).card) * ((V 2).card * (V 3).card) :=
    Nat.mul_le_mul hab hcd
  have h2 : 4 * ((V 0).card * (V 1).card) ≤ ((V 0).card + (V 1).card) * ((V 0).card + (V 1).card) := by
    have : (4 * ((V 0).card * (V 1).card) : ℤ) ≤ ((V 0).card + (V 1).card) * ((V 0).card + (V 1).card) := by
      nlinarith [sq_nonneg (((V 0).card : ℤ) - (V 1).card)]
    exact_mod_cast this
  have h2' : 4 * ((V 2).card * (V 3).card) ≤ ((V 2).card + (V 3).card) * ((V 2).card + (V 3).card) := by
    have : (4 * ((V 2).card * (V 3).card) : ℤ) ≤ ((V 2).card + (V 3).card) * ((V 2).card + (V 3).card) := by
      nlinarith [sq_nonneg (((V 2).card : ℤ) - (V 3).card)]
    exact_mod_cast this
  have h3 : (4 * A.card) * (4 * A.card) ≤
      (((V 0).card + (V 1).card) * ((V 2).card + (V 3).card)) *
      (((V 0).card + (V 1).card) * ((V 2).card + (V 3).card)) := by
    nlinarith [Nat.mul_le_mul h2 h2']
  have h4 : 4 * A.card ≤ ((V 0).card + (V 1).card) * ((V 2).card + (V 3).card) :=
    Nat.mul_self_le_mul_self_iff.mp h3
  have h5 : 4 * (((V 0).card + (V 1).card) * ((V 2).card + (V 3).card)) ≤
      ((V 0).card + (V 1).card + (V 2).card + (V 3).card) *
      ((V 0).card + (V 1).card + (V 2).card + (V 3).card) := by
    have : (4 * (((V 0).card + (V 1).card) * ((V 2).card + (V 3).card)) : ℤ) ≤
        ((V 0).card + (V 1).card + (V 2).card + (V 3).card) *
        ((V 0).card + (V 1).card + (V 2).card + (V 3).card) := by
      nlinarith [sq_nonneg (((V 0).card : ℤ) + (V 1).card - (V 2).card - (V 3).card)]
    exact_mod_cast this
  have h6 := Nat.mul_le_mul hs hs
  rw [sq]
  nlinarith

lemma det_eq_zero_of_affine {x y z : ℝ²} {s : ℝ} (hz : z = (1 - s) • x + s • y) :
    (y 0 - x 0) * (z 1 - x 1) - (y 1 - x 1) * (z 0 - x 0) = 0 := by
  have hz0 : z 0 = (1 - s) * x 0 + s * y 0 := by
    rw [hz]
    simp [PiLp.add_apply, PiLp.smul_apply]
  have hz1 : z 1 = (1 - s) * x 1 + s * y 1 := by
    rw [hz]
    simp [PiLp.add_apply, PiLp.smul_apply]
  rw [hz0, hz1]
  ring

lemma det_eq_zero_of_mem_line {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    {x y z : ℝ²} (hx : x ∈ L) (hy : y ∈ L) (hz : z ∈ L) (hxy : x ≠ y) :
    (y 0 - x 0) * (z 1 - x 1) - (y 1 - x 1) * (z 0 - x 0) = 0 := by
  rw [← line_eq_of_four hL hx hy hxy, mem_affineSpan_pair_iff_exists_lineMap_eq] at hz
  obtain ⟨s, rfl⟩ := hz
  refine det_eq_zero_of_affine (s := s) ?_
  rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
  module

lemma mem_line_of_det_eq_zero {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    {x y z : ℝ²} (hx : x ∈ L) (hy : y ∈ L) (hx0 : x 0 ≠ y 0)
    (hD : (y 0 - x 0) * (z 1 - x 1) - (y 1 - x 1) * (z 0 - x 0) = 0) :
    z ∈ L := by
  have hxy : x ≠ y := fun h => hx0 (congrArg (fun r => r 0) h)
  have hyx0 : y 0 - x 0 ≠ 0 := sub_ne_zero.mpr hx0.symm
  rw [← line_eq_of_four hL hx hy hxy, mem_affineSpan_pair_iff_exists_lineMap_eq]
  refine ⟨(z 0 - x 0) / (y 0 - x 0), ?_⟩
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add,
      PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    change (z 0 - x 0) / (y 0 - x 0) * (y 0 - x 0) + x 0 = z 0
    rw [div_mul_cancel₀ _ hyx0]
    ring
  · simp only [Fin.mk_one, Fin.isValue, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add,
      PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    change (z 0 - x 0) / (y 0 - x 0) * (y 1 - x 1) + x 1 = z 1
    have hmul : ((z 0 - x 0) / (y 0 - x 0) * (y 1 - x 1) + x 1 - z 1) * (y 0 - x 0) = 0 := by
      calc
        ((z 0 - x 0) / (y 0 - x 0) * (y 1 - x 1) + x 1 - z 1) * (y 0 - x 0)
            = ((z 0 - x 0) / (y 0 - x 0) * (y 0 - x 0)) * (y 1 - x 1) + (x 1 - z 1) * (y 0 - x 0) := by ring
        _ = (z 0 - x 0) * (y 1 - x 1) + (x 1 - z 1) * (y 0 - x 0) := by rw [div_mul_cancel₀ _ hyx0]
        _ = -((y 0 - x 0) * (z 1 - x 1) - (y 1 - x 1) * (z 0 - x 0)) := by ring
        _ = 0 := by rw [hD, neg_zero]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hyx0)

lemma flat_triangle_ratio_eq_one {S : Finset ℝ²} {V : Fin 4 → Finset ℝ²}
    (hVS : ∀ i, V i ⊆ S) (hdisj : ∀ i j, i ≠ j → Disjoint (V i) (V j))
    {P : AffineSubspace ℝ ℝ² → Fin 4 → ℝ²}
    {L M N : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      (∀ i, P L i ∈ V i ∧ P L i ∈ L ∧ ((V i).filter fun p => p ∈ L).card = 1) ∧
      (∀ p ∈ S, ∀ q ∈ S, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0 ∧ p 1 ≠ q 1))
    (hM : M ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      ∀ i, P M i ∈ V i ∧ P M i ∈ M ∧ ((V i).filter fun p => p ∈ M).card = 1)
    (hN : N ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      ∀ i, P N i ∈ V i ∧ P N i ∈ N ∧ ((V i).filter fun p => p ∈ N).card = 1)
    (hMy : P M 1 = P L 1) (hNx : P N 0 = P L 0) (hNz : P N 2 = P M 2)
    {t u v : ℝ}
    (ht : P L 2 = (1 - t) • P L 0 + t • P L 1)
    (hu : P M 2 = (1 - u) • P L 0 + u • P N 1)
    (hv : P M 2 = (1 - v) • P M 0 + v • P L 1)
    (hD : (P L 1 0 - P L 0 0) * (P M 2 1 - P L 0 1) - (P L 1 1 - P L 0 1) * (P M 2 0 - P L 0 0) = 0) :
    (1 - u) * (t / (1 - t)) / v = 1 := by
  set x := P L 0
  set y := P L 1
  set w := P L 2
  set q := P M 0
  set z := P M 2
  set p := P N 1
  have hxV : x ∈ V 0 := (hL.2.1 0).1
  have hyV : y ∈ V 1 := (hL.2.1 1).1
  have hwV : w ∈ V 2 := (hL.2.1 2).1
  have hzV : z ∈ V 2 := (hM.2 2).1
  have hxL : x ∈ L := (hL.2.1 0).2.1
  have hyL : y ∈ L := (hL.2.1 1).2.1
  have hwL : w ∈ L := (hL.2.1 2).2.1
  have hxy : x ≠ y := fun h => Finset.disjoint_left.mp (hdisj 0 1 (by decide)) hxV (h ▸ hyV)
  have hxw : x ≠ w := fun h => Finset.disjoint_left.mp (hdisj 0 2 (by decide)) hxV (h ▸ hwV)
  have hyw : y ≠ w := fun h => Finset.disjoint_left.mp (hdisj 1 2 (by decide)) hyV (h ▸ hwV)
  have hx0 : x 0 ≠ y 0 := (hL.2.2 x (hVS 0 hxV) y (hVS 1 hyV) hxL hyL hxy).1
  have hzL : z ∈ L := mem_line_of_det_eq_zero hL.1 hxL hyL hx0 hD
  have hzw : z = w := unique_on_line (hL.2.1 2).2.2 hzV hzL hwV hwL
  have hyM : y ∈ M := hMy ▸ (hM.2 1).2.1
  have hwM : w ∈ M := hzw ▸ (hM.2 2).2.1
  have hML : M = L := line_eq_of_two_mem hM.1 hL.1 hyM hwM hyL hwL hyw
  have hxN : x ∈ N := hNx ▸ (hN.2 0).2.1
  have hwN : w ∈ N := hzw ▸ hNz ▸ (hN.2 2).2.1
  have hNL : N = L := line_eq_of_two_mem hN.1 hL.1 hxN hwN hxL hwL hxw
  have hqx : q = x := by dsimp [q, x]; rw [hML]
  have hpy : p = y := by dsimp [p, y]; rw [hNL]
  rw [hzw, hpy] at hu
  rw [hzw, hqx] at hv
  have hyx_ne : y - x ≠ 0 := sub_ne_zero.mpr hxy.symm
  have hut : u = t := by
    have hdiff : (u - t) • (y - x) = 0 := by
      calc
        (u - t) • (y - x) = ((1 - u) • x + u • y) - ((1 - t) • x + t • y) := by module
        _ = w - w := by rw [← hu, ← ht]
        _ = 0 := sub_self w
    exact sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_right hyx_ne)
  have hvt : v = t := by
    have hdiff : (v - t) • (y - x) = 0 := by
      calc
        (v - t) • (y - x) = ((1 - v) • x + v • y) - ((1 - t) • x + t • y) := by module
        _ = w - w := by rw [← hv, ← ht]
        _ = 0 := sub_self w
    exact sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_right hyx_ne)
  have ht0 : t ≠ 0 := by
    intro h0
    apply hxw
    symm
    rw [ht, h0]
    simp
  have ht1 : 1 - t ≠ 0 := by
    intro h1
    have ht_one : t = 1 := by linarith
    apply hyw
    symm
    rw [ht, ht_one]
    simp
  rw [hut, hvt]
  field_simp

lemma pos_ratio_of_order_type {s : Fin 3} {t u v : ℝ}
    (ht : (s = 0 ∧ t < 0) ∨ (s = 1 ∧ 0 < t ∧ t < 1) ∨ (s = 2 ∧ 1 < t))
    (hu : (s = 0 ∧ u < 0) ∨ (s = 1 ∧ 0 < u ∧ u < 1) ∨ (s = 2 ∧ 1 < u))
    (hv : (s = 0 ∧ v < 0) ∨ (s = 1 ∧ 0 < v ∧ v < 1) ∨ (s = 2 ∧ 1 < v)) :
    0 < (1 - u) * (t / (1 - t)) / v := by
  fin_cases s
  · simp only [Fin.zero_eta, true_and, Fin.reduceEq, false_and, or_false] at ht hu hv
    exact div_pos_of_neg_of_neg
      (mul_neg_of_pos_of_neg (by linarith) (div_neg_of_neg_of_pos ht (by linarith))) hv
  · simp only [Fin.mk_one, Fin.reduceEq, false_and, true_and, false_or, or_false] at ht hu hv
    have h1 : 0 < 1 - u := by linarith
    have h2 : 0 < 1 - t := by linarith
    have h3 : 0 < t := ht.1
    have h4 : 0 < v := hv.1
    positivity
  · simp only [Fin.reduceFinMk, Fin.reduceEq, false_and, true_and, false_or] at ht hu hv
    exact div_pos
      (mul_pos_of_neg_of_neg (by linarith) (div_neg_of_pos_of_neg (by linarith) (by linarith)))
      (by linarith)

lemma lift_core_solution {s : Fin 3} {S : Finset ℝ²} {V : Fin 4 → Finset ℝ²}
    {A A₀ B : Finset (AffineSubspace ℝ ℝ²)} {P : AffineSubspace ℝ ℝ² → Fin 4 → ℝ²}
    {K : Finset ℝ} {k : ℕ}
    (hVS : ∀ i, V i ⊆ S) (hdisj : ∀ i j, i ≠ j → Disjoint (V i) (V j))
    (hA₀A : A₀ ⊆ A) (hBA₀ : B ⊆ A₀)
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      (∀ i, P L i ∈ V i ∧ P L i ∈ L ∧ ((V i).filter fun p => p ∈ L).card = 1) ∧
      (∀ p ∈ S, ∀ q ∈ S, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0 ∧ p 1 ≠ q 1))
    (hord : ∀ L ∈ A₀, ∀ t : ℝ, P L 2 = (1 - t) • P L 0 + t • P L 1 →
      (s = 0 ∧ t < 0) ∨ (s = 1 ∧ 0 < t ∧ t < 1) ∨ (s = 2 ∧ 1 < t))
    (hKcard : K.card ≤ k)
    (hK : ∀ L ∈ B, ∀ M ∈ B, ∀ N ∈ B, L ≠ M → L ≠ N → M ≠ N →
      let x := P L 0
      let y := P L 1
      let w := P L 2
      let q := P M 0
      let z := P M 2
      let p := P N 1
      P M 1 = y → P N 0 = x → P N 2 = z → w ≠ z → p ≠ y → q ≠ x →
      ∀ t u v : ℝ, w = (1 - t) • x + t • y → z = (1 - u) • x + u • p → z = (1 - v) • q + v • y →
      let D (a b h : ℝ²) := (b 0 - a 0) * (h 1 - a 1) - (b 1 - a 1) * (h 0 - a 0)
      D x y z ≠ 0 → D p q (P L 3) ≠ 0 → D w p (P M 3) ≠ 0 → D q w (P N 3) ≠ 0 →
      Real.log ((1 - u) * (t / (1 - t)) / v) ∈ K) :
    ∃ Ku : Finset ℝˣ, Ku.card ≤ k + 1 ∧
      ∀ L ∈ B, ∀ M ∈ B, ∀ N ∈ B,
      let x := P L 0
      let y := P L 1
      let w := P L 2
      let q := P M 0
      let z := P M 2
      let p := P N 1
      P M 1 = y → P N 0 = x → P N 2 = z →
      ∀ t u v : ℝ, w = (1 - t) • x + t • y → z = (1 - u) • x + u • p → z = (1 - v) • q + v • y →
      let D (a b h : ℝ²) := (b 0 - a 0) * (h 1 - a 1) - (b 1 - a 1) * (h 0 - a 0)
      let m : ℕ := if D x y z = 0 then 0 else (if D p q (P L 3) = 0 then 1 else 0) +
        (if D w p (P M 3) = 0 then 1 else 0) + (if D q w (P N 3) = 0 then 1 else 0)
      m = 0 → ∃ a ∈ Ku, (a : ℝ) = (1 - u) * (t / (1 - t)) / v := by
  let expU : ℝ → ℝˣ := fun c => Units.mk0 (Real.exp c) (Real.exp_pos c).ne'
  let Ku : Finset ℝˣ := insert 1 (K.image expU)
  refine ⟨Ku, ?_, ?_⟩
  · calc
      Ku.card ≤ (K.image expU).card + 1 := Finset.card_insert_le _ _
      _ ≤ K.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
      _ ≤ k + 1 := Nat.add_le_add_right hKcard 1
  · intro L hLB M hMB N hNB
    dsimp only
    intro hMy hNx hNz t u v ht hu hv hm
    have hL0 := hBA₀ hLB
    have hM0 := hBA₀ hMB
    have hN0 := hBA₀ hNB
    have hLA := hA L (hA₀A hL0)
    have hMA := hA M (hA₀A hM0)
    have hNA := hA N (hA₀A hN0)
    let D (a b h : ℝ²) := (b 0 - a 0) * (h 1 - a 1) - (b 1 - a 1) * (h 0 - a 0)
    by_cases hD : D (P L 0) (P L 1) (P M 2) = 0
    · refine ⟨1, Finset.mem_insert_self _ _, ?_⟩
      have h1 := flat_triangle_ratio_eq_one hVS hdisj hLA ⟨hMA.1, hMA.2.1⟩ ⟨hNA.1, hNA.2.1⟩
        hMy hNx hNz ht hu hv hD
      simp [h1]
    · have hxy : P L 0 ≠ P L 1 := fun h =>
        Finset.disjoint_left.mp (hdisj 0 1 (by decide)) (hLA.2.1 0).1 (h ▸ (hLA.2.1 1).1)
      have hxz : P L 0 ≠ P M 2 := fun h =>
        Finset.disjoint_left.mp (hdisj 0 2 (by decide)) (hLA.2.1 0).1 (h ▸ (hMA.2.1 2).1)
      have hyz : P L 1 ≠ P M 2 := fun h =>
        Finset.disjoint_left.mp (hdisj 1 2 (by decide)) (hLA.2.1 1).1 (h ▸ (hMA.2.1 2).1)
      have hLM : L ≠ M := by
        intro heq
        apply hD
        have hzw : P M 2 = P L 2 := by rw [heq]
        rw [hzw]
        exact det_eq_zero_of_affine ht
      have hLN : L ≠ N := by
        intro heq
        apply hD
        have hzw : P M 2 = P L 2 := by rw [← hNz, heq]
        rw [hzw]
        exact det_eq_zero_of_affine ht
      have hMN : M ≠ N := by
        intro heq
        apply hD
        have hxM : P L 0 ∈ M := heq ▸ hNx ▸ (hNA.2.1 0).2.1
        have hyM : P L 1 ∈ M := hMy ▸ (hMA.2.1 1).2.1
        have hzM : P M 2 ∈ M := (hMA.2.1 2).2.1
        exact det_eq_zero_of_mem_line hMA.1 hxM hyM hzM hxy
      have hwz : P L 2 ≠ P M 2 := by
        intro h
        exact hLM (line_eq_of_two_mem hLA.1 hMA.1 (hLA.2.1 1).2.1 (h ▸ (hLA.2.1 2).2.1)
          (hMy ▸ (hMA.2.1 1).2.1) (hMA.2.1 2).2.1 hyz)
      have hpy : P N 1 ≠ P L 1 := by
        intro h
        exact hLN (line_eq_of_two_mem hLA.1 hNA.1 (hLA.2.1 0).2.1 (hLA.2.1 1).2.1
          (hNx ▸ (hNA.2.1 0).2.1) (h ▸ (hNA.2.1 1).2.1) hxy)
      have hqx : P M 0 ≠ P L 0 := by
        intro h
        exact hMN (line_eq_of_two_mem hMA.1 hNA.1 (h ▸ (hMA.2.1 0).2.1) (hMA.2.1 2).2.1
          (hNx ▸ (hNA.2.1 0).2.1) (hNz ▸ (hNA.2.1 2).2.1) hxz)
      change (if D (P L 0) (P L 1) (P M 2) = 0 then 0
        else (if D (P N 1) (P M 0) (P L 3) = 0 then 1 else 0) +
          (if D (P L 2) (P N 1) (P M 3) = 0 then 1 else 0) +
          (if D (P M 0) (P L 2) (P N 3) = 0 then 1 else 0)) = 0 at hm
      rw [if_neg hD] at hm
      have hDL : D (P N 1) (P M 0) (P L 3) ≠ 0 := by
        intro h0; rw [if_pos h0] at hm; omega
      have hDM : D (P L 2) (P N 1) (P M 3) ≠ 0 := by
        intro h0; rw [if_pos h0] at hm; omega
      have hDN : D (P M 0) (P L 2) (P N 3) ≠ 0 := by
        intro h0; rw [if_pos h0] at hm; omega
      have hot := hord L hL0 t ht
      have huN : P N 2 = (1 - u) • P N 0 + u • P N 1 := by rw [hNz, hNx]; exact hu
      have hou := hord N hN0 u huN
      have hvM : P M 2 = (1 - v) • P M 0 + v • P M 1 := by rw [hMy]; exact hv
      have hov := hord M hM0 v hvM
      have hpos : 0 < (1 - u) * (t / (1 - t)) / v := pos_ratio_of_order_type hot hou hov
      have hlog : Real.log ((1 - u) * (t / (1 - t)) / v) ∈ K :=
        hK L hLB M hMB N hNB hLM hLN hMN hMy hNx hNz hwz hpy hqx t u v ht hu hv hD hDL hDM hDN
      refine ⟨expU (Real.log ((1 - u) * (t / (1 - t)) / v)),
        Finset.mem_insert_of_mem (Finset.mem_image_of_mem expU hlog), ?_⟩
      simp [expU, Real.exp_log hpos]

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R3_H2_R1_H3_R3.H2 := by
  intro h1 h2 ρ hρ
  by_cases hρ16 : 16 * ρ ≤ 1
  · have hρ6 : 0 < ρ / 6 := by linarith
    have hρ6_16 : 16 * (ρ / 6) ≤ 1 := by linarith
    obtain ⟨k0, η0, hη0, n0, hn0⟩ := h2 (ρ / 6) hρ6 hρ6_16 0
    obtain ⟨k1, η1, hη1, n1, hn1⟩ := h2 (ρ / 6) hρ6 hρ6_16 1
    obtain ⟨k2, η2, hη2, n2, hn2⟩ := h2 (ρ / 6) hρ6 hρ6_16 2
    let kmax : ℕ := max k0 (max k1 k2)
    let η : ℝ := min η0 (min η1 η2)
    have hη : 0 < η := lt_min hη0 (lt_min hη1 hη2)
    refine ⟨kmax + 1, η, hη, max 1 (max n0 (max n1 n2)), ?_⟩
    intro S V hS hcol hVS hdisj hdenseV A P hdenseA hA
    obtain ⟨s, A₀, hA₀A, hA₀card, hA₀deg, hord⟩ :=
      h1 ρ hρ S V hVS hdisj A P hdenseA (fun L hL => ⟨(hA L hL).1, (hA L hL).2.1⟩)
    have hSnn : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
    have hS2nn : (0 : ℝ) ≤ (S.card : ℝ) ^ 2 := sq_nonneg _
    have hdenseV6 : ∀ i, (ρ / 6) * (S.card : ℝ) ≤ (V i).card := fun i =>
      (mul_le_mul_of_nonneg_right (by linarith : ρ / 6 ≤ ρ) hSnn).trans (hdenseV i)
    have hA₀good : ∀ L ∈ A₀, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        (∀ i, P L i ∈ V i ∧ P L i ∈ L ∧ ((V i).filter fun p => p ∈ L).card = 1) ∧
        (∀ p ∈ S, ∀ q ∈ S, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0 ∧ p 1 ≠ q 1) ∧
        (∀ i, (ρ / 6) * (S.card : ℝ) ≤ (A₀.filter fun M => P M i = P L i).card) ∧
        (∀ t : ℝ, P L 2 = (1 - t) • P L 0 + t • P L 1 →
          (s = 0 ∧ t < 0) ∨ (s = 1 ∧ 0 < t ∧ t < 1) ∨ (s = 2 ∧ 1 < t)) := fun L hL =>
      ⟨(hA L (hA₀A hL)).1, (hA L (hA₀A hL)).2.1, (hA L (hA₀A hL)).2.2, hA₀deg L hL, hord L hL⟩
    fin_cases s
    · obtain ⟨B, hBA₀, hBcard, K, hKcard, hK⟩ :=
        hn0 S V ((le_max_left n0 _).trans ((le_max_right 1 _).trans hS)) hcol hVS hdisj hdenseV6
          A₀ P hA₀card hA₀good
      obtain ⟨Ku, hKucard, hKu⟩ :=
        lift_core_solution hVS hdisj hA₀A hBA₀ hA hord (hKcard.trans (le_max_left _ _)) hK
      refine ⟨B, hBA₀.trans hA₀A, ?_, Ku, hKucard, hKu⟩
      exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hS2nn).trans hBcard
    · obtain ⟨B, hBA₀, hBcard, K, hKcard, hK⟩ :=
        hn1 S V ((le_max_left n1 _).trans ((le_max_right n0 _).trans ((le_max_right 1 _).trans hS)))
          hcol hVS hdisj hdenseV6 A₀ P hA₀card hA₀good
      obtain ⟨Ku, hKucard, hKu⟩ :=
        lift_core_solution hVS hdisj hA₀A hBA₀ hA hord
          (hKcard.trans ((le_max_left _ _).trans (le_max_right _ _))) hK
      refine ⟨B, hBA₀.trans hA₀A, ?_, Ku, hKucard, hKu⟩
      exact (mul_le_mul_of_nonneg_right ((min_le_right η0 (min η1 η2)).trans (min_le_left η1 η2)) hS2nn).trans hBcard
    · obtain ⟨B, hBA₀, hBcard, K, hKcard, hK⟩ :=
        hn2 S V ((le_max_right n1 _).trans ((le_max_right n0 _).trans ((le_max_right 1 _).trans hS)))
          hcol hVS hdisj hdenseV6 A₀ P hA₀card hA₀good
      obtain ⟨Ku, hKucard, hKu⟩ :=
        lift_core_solution hVS hdisj hA₀A hBA₀ hA hord
          (hKcard.trans ((le_max_right _ _).trans (le_max_right _ _))) hK
      refine ⟨B, hBA₀.trans hA₀A, ?_, Ku, hKucard, hKu⟩
      exact (mul_le_mul_of_nonneg_right ((min_le_right η0 (min η1 η2)).trans (min_le_right η1 η2)) hS2nn).trans hBcard
  · refine ⟨0, 1, by norm_num, 1, ?_⟩
    intro S V hS _ hVS hdisj _ A P hdenseA hA
    exfalso
    have hcap16 : 16 * A.card ≤ S.card ^ 2 :=
      turan_cap_16 hVS hdisj (fun L hL => ⟨(hA L hL).1, fun i => ⟨((hA L hL).2.1 i).1, ((hA L hL).2.1 i).2.1⟩⟩)
    have hcapR : (16 : ℝ) * (A.card : ℝ) ≤ (S.card : ℝ) ^ 2 := by exact_mod_cast hcap16
    have hS1 : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hS
    have hS2 : (0 : ℝ) < (S.card : ℝ) ^ 2 := by nlinarith
    have hgt : 1 < 16 * ρ := lt_of_not_ge hρ16
    nlinarith

end OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R3_H2_R1_H3_R3_H2_R1
