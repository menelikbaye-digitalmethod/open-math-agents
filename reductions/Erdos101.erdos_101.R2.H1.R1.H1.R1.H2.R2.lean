import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R1

/-!
# First-Coordinate Cherry Energy and Middle-Pivot Bijection for `Erdos101.R2.H1.R1.H1.R1.H2`

We decompose the affine-odds cycle-balance subsystem goal
`OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1.H2` into two unconditional extremal
invariants on line-injective triples `T` (`H1`, `H2`) and an enriched cycle-balance
extraction core (`H3`).
-/

namespace OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H2_R2

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles Finset
open scoped BigOperators Classical

/-- First-coordinate fiber cap and Cauchy–Schwarz cubic cherry energy on `T`. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ →
    ∀ (S : Finset ℝ²) (T : Finset (S × S × S)),
      (T : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
      δ * (S.card : ℝ) ^ 2 ≤ T.card →
      (∀ x : S, (T.filter (fun e => e.1 = x)).card ≤ S.card) ∧
      δ ^ 2 * (S.card : ℝ) ^ 3 ≤ ∑ x : S, ((T.filter (fun e => e.1 = x)).card : ℝ) ^ 2

/-- Middle-pivot linear star with bijective first-coordinate shadow. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ →
    ∀ (S : Finset ℝ²) (T : Finset (S × S × S)),
      1 ≤ S.card →
      (T : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
      δ * (S.card : ℝ) ^ 2 ≤ T.card →
      ∃ y₀ : S,
        δ * S.card ≤ (T.filter (fun e => e.2.1 = y₀)).card ∧
        ((T.filter (fun e => e.2.1 = y₀)).image (fun e => e.1)).card =
          (T.filter (fun e => e.2.1 = y₀)).card

/-- Enriched affine-odds cycle-balance subsystem extraction equipped with `H1` and `H2`. -/
def H3 : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ S : Finset ℝ²,
    N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ (T : Finset (S × S × S)) (a b : (S × S × S) → ℝˣ), (ExplicitDisjoint T ∧
      (T : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) ∧
      (∀ e ∈ T, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
        line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²)) ∧
      (∃ c : ℝ² → Fin 3, ∀ e ∈ T, c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2) ∧
      (∀ e ∈ T, (a e : ℝ) + (b e : ℝ) = 1 ∧
        (e.2.2 : ℝ²) = (a e : ℝ) • (e.1 : ℝ²) + (b e : ℝ) • (e.2.1 : ℝ²))) →
    ρ * (S.card : ℝ) ^ 2 ≤ T.card →
    (∀ x i j, Relation.EqvGen (fun p q : ℝ² × ℝˣ =>
        ∃ e ∈ T, (e.2.2 : ℝ²) = p.1 ∧ (e.1 : ℝ²) = q.1 ∧ a e = q.2 / p.2)
        (x, i) (x, j) → i = j) →
    (∀ x : S, (T.filter (fun e => e.1 = x)).card ≤ S.card) →
    ρ ^ 2 * (S.card : ℝ) ^ 3 ≤ ∑ x : S, ((T.filter (fun e => e.1 = x)).card : ℝ) ^ 2 →
    (∃ y₀ : S,
      ρ * S.card ≤ (T.filter (fun e => e.2.1 = y₀)).card ∧
      ((T.filter (fun e => e.2.1 = y₀)).image (fun e => e.1)).card =
        (T.filter (fun e => e.2.1 = y₀)).card) →
    ∃ U ⊆ T, η * (S.card : ℝ) ^ 2 ≤ U.card ∧ (∀ x i j, Relation.EqvGen (fun p q : ℝ² × ℝˣ =>
        ∃ e ∈ U, (e.1 : ℝ²) = p.1 ∧ (e.2.1 : ℝ²) = q.1 ∧ b e / a e = q.2 / p.2)
        (x, i) (x, j) → i = j)

lemma one_le_max (N : ℕ) : 1 ≤ max 1 N := le_max_left 1 N

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1.H2 := by
  intro h1 h2 h3 ρ hρ
  obtain ⟨η, hη, N₀, hN₀⟩ := h3 ρ hρ
  refine ⟨η, hη, max 1 N₀, fun S hN hNC T a b hmarked hT hbal1 => ?_⟩
  have hS1 : 1 ≤ S.card := (one_le_max N₀).trans hN
  have hSN₀ : N₀ ≤ S.card := (le_max_right 1 N₀).trans hN
  obtain ⟨hcap, hch⟩ := h1 ρ hρ S T hmarked.2.1 hT
  have hpiv := h2 ρ hρ S T hS1 hmarked.2.1 hT
  exact hN₀ S hSN₀ hNC T a b hmarked hT hbal1 hcap hch hpiv

end OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H2_R2
