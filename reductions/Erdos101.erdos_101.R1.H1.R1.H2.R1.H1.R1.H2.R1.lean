import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-!
# Non-Vertical Pencil Pruning for Cross-Component Curve Secants

We reduce `OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H1_R1.H2` by removing vertical four-point
secants from each external center's pencil `A`: at most one vertical four-point line passes
through any fixed point `p`, so removing vertical lines lowers `|A|` by at most `1`, leaving
`≥ (τ / 2) |S|` non-vertical cross-component secants for large `|S|`.
-/

namespace OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H1_R1_H2_R1

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- At most one vertical four-point line of `S` passes through any given point `p`. -/
def H1 : Prop :=
  ∀ (S : Finset ℝ²) (p : ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)),
    (∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    (A.filter (fun L => ∃ x ∈ S, ∃ y ∈ S, x ∈ L ∧ y ∈ L ∧ x ≠ y ∧ x 0 = y 0)).card ≤ 1

/-- Cross-component matching extraction with every secant line in each center's pencil
assumed non-vertical. -/
def H2 : Prop :=
  ∀ d m : ℕ, 25 ≤ m → ∀ τ : ℝ, 0 < τ → ∃ C : ℕ, 0 < C ∧ ∃ N : ℕ,
    ∀ S T : Finset ℝ², N ≤ S.card → T ⊆ S → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ Q₁ Q₂ : MvPolynomial (Fin 2) ℝ, Irreducible Q₁ → Irreducible Q₂ → Q₁ ≠ Q₂ →
      2 ≤ Q₁.totalDegree → 2 ≤ Q₂.totalDegree → Q₁.totalDegree + Q₂.totalDegree ≤ d →
      (∀ p ∈ T, eval (fun i => p i) Q₁ ≠ 0 ∧ eval (fun i => p i) Q₂ ≠ 0) →
      τ * S.card ≤ T.card →
      (∀ p ∈ T, ∃ A : Finset (AffineSubspace ℝ ℝ²), τ * S.card ≤ A.card ∧
        ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          (∀ x ∈ S, ∀ y ∈ S, x ∈ L → y ∈ L → x ≠ y → x 0 ≠ y 0) ∧
          ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ x ∈ L ∧ y ∈ L ∧
            eval (fun i => x i) Q₁ = 0 ∧ eval (fun i => y i) Q₂ = 0) →
      ∃ W : Finset (ℝ² × ℝ²), ∃ U ⊆ T, S.card ≤ C * U.card ∧
        W ⊆ S ×ˢ S ∧ W.card = m ∧ Set.InjOn Prod.fst (W : Set (ℝ² × ℝ²)) ∧
        Set.InjOn Prod.snd (W : Set (ℝ² × ℝ²)) ∧
        ∀ p ∈ U, ∃ q ∈ T, p ≠ q ∧ ∀ v ∈ W,
          (eval (fun i => v.1 i) Q₁ = 0 ∨ eval (fun i => v.1 i) Q₂ = 0) ∧
          (eval (fun i => v.2 i) Q₁ = 0 ∨ eval (fun i => v.2 i) Q₂ = 0) ∧
          ∃ w ∈ S, (eval (fun i => w i) Q₁ = 0 ∨ eval (fun i => w i) Q₂ = 0) ∧
            w ≠ v.1 ∧ w ≠ v.2 ∧ w ∉ line[ℝ, p, q] ∧
            w ∈ line[ℝ, p, v.1] ∧ w ∈ line[ℝ, q, v.2] ∧
            line[ℝ, p, v.1] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
            line[ℝ, q, v.2] ∈ linesWithPointsFor 4 (S : Set ℝ²)

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 d m hm τ hτ
  obtain ⟨C, hC, N₀, hN₀⟩ := h2 d m hm (τ / 2) (by linarith)
  let N₁ : ℕ := max 1 (Nat.ceil (2 / τ) + 1)
  refine ⟨C, hC, max N₀ N₁, ?_⟩
  intro S T hSN hTS hcap Q₁ Q₂ hQ₁ hQ₂ hQne hQ₁2 hQ₂2 hQd hTnz hTcard hTpen
  have hS_ge : 2 / τ ≤ (S.card : ℝ) := by
    have hc : 2 / τ ≤ (Nat.ceil (2 / τ) : ℝ) := Nat.le_ceil _
    have hle : Nat.ceil (2 / τ) ≤ S.card :=
      le_trans (Nat.le_succ _) ((le_max_right 1 _).trans ((le_max_right N₀ N₁).trans hSN))
    exact hc.trans (by exact_mod_cast hle)
  have h1_le : (1 : ℝ) ≤ (τ / 2) * (S.card : ℝ) := by
    have := (div_le_iff₀ hτ).mp hS_ge
    linarith
  have hSnn : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
  refine hN₀ S T ((le_max_left N₀ N₁).trans hSN) hTS hcap Q₁ Q₂ hQ₁ hQ₂ hQne hQ₁2 hQ₂2 hQd hTnz (by nlinarith) ?_
  intro p hp
  obtain ⟨A, hAcard, hA⟩ := hTpen p hp
  let Av := A.filter (fun L => ∃ x ∈ S, ∃ y ∈ S, x ∈ L ∧ y ∈ L ∧ x ≠ y ∧ x 0 = y 0)
  let Anv := A.filter (fun L => ∀ x ∈ S, ∀ y ∈ S, x ∈ L → y ∈ L → x ≠ y → x 0 ≠ y 0)
  have hAsub : A ⊆ Av ∪ Anv := by
    intro L hL
    by_cases hv : ∃ x ∈ S, ∃ y ∈ S, x ∈ L ∧ y ∈ L ∧ x ≠ y ∧ x 0 = y 0
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hL, hv⟩)
    · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hL, ?_⟩)
      intro x hx y hy hxL hyL hxy h0
      exact hv ⟨x, hx, y, hy, hxL, hyL, hxy, h0⟩
  have hcard_le : A.card ≤ Av.card + Anv.card :=
    (Finset.card_le_card hAsub).trans (Finset.card_union_le Av Anv)
  have hcard_R : (A.card : ℝ) ≤ (Av.card : ℝ) + (Anv.card : ℝ) := by exact_mod_cast hcard_le
  have hv1 : (Av.card : ℝ) ≤ 1 := by
    exact_mod_cast h1 S p A (fun L hL => ⟨(hA L hL).1, (hA L hL).2.1⟩)
  refine ⟨Anv, by linarith, ?_⟩
  intro L hL
  obtain ⟨hLA, hnv⟩ := Finset.mem_filter.mp hL
  obtain ⟨hpL, h4, hxy⟩ := hA L hLA
  exact ⟨hpL, h4, hnv, hxy⟩

end OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H1_R1_H2_R1
