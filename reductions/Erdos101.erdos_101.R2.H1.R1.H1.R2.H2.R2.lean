import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R2

/-!
# First-Coordinate Cherry Energy and Middle-Pivot Bijection for `Erdos101.R2.H1.R1.H1.R2.H2`

We decompose the scalar projective-division weighting goal
`OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R2.H2` into two unconditional extremal
invariants on line-injective tripartite triples `T` (`H1`, `H2`) and an enriched
scalar weighting core (`H3`).
-/

namespace OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R2

open EuclideanGeometry Finset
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

/-- Enriched scalar projective-division weighting equipped with `H1` and `H2`. -/
def H3 : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ S : Finset ℝ²,
    N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ S1 S2 S3 : Finset ℝ²,
      S1 ⊆ S ∧ S2 ⊆ S ∧ S3 ⊆ S ∧
      Disjoint S1 S2 ∧ Disjoint S1 S3 ∧ Disjoint S2 S3 →
    ∀ T : Finset (S × S × S), ρ * (S.card : ℝ) ^ 2 ≤ T.card →
      (T : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
      (∀ e ∈ T, (e.1 : ℝ²) ∈ S1 ∧ (e.2.1 : ℝ²) ∈ S2 ∧ (e.2.2 : ℝ²) ∈ S3 ∧
        line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
      (∀ x : S, (T.filter (fun e => e.1 = x)).card ≤ S.card) →
      ρ ^ 2 * (S.card : ℝ) ^ 3 ≤ ∑ x : S, ((T.filter (fun e => e.1 = x)).card : ℝ) ^ 2 →
      (∃ y₀ : S,
        ρ * S.card ≤ (T.filter (fun e => e.2.1 = y₀)).card ∧
        ((T.filter (fun e => e.2.1 = y₀)).image (fun e => e.1)).card =
          (T.filter (fun e => e.2.1 = y₀)).card) →
    ∃ U ⊆ T, η * (S.card : ℝ) ^ 2 ≤ U.card ∧
      ∃ h s : ℝ² → ℝˣ, (∀ x ∈ S, s x ≠ 1) ∧
        ∀ e ∈ U, ∀ t : ℝ,
          (e.2.2 : ℝ²) = (1 - t) • (e.1 : ℝ²) + t • (e.2.1 : ℝ²) →
          (h e.2.2 : ℝ) = (1 - (s e.1 : ℝ)) * (h e.1 : ℝ) + (s e.1 : ℝ) * (h e.2.1 : ℝ) ∧
          t * (h e.2.2 : ℝ) = (s e.1 : ℝ) * (h e.2.1 : ℝ)

lemma one_le_max (N : ℕ) : 1 ≤ max 1 N := le_max_left 1 N

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R2.H2 := by
  intro h1 h2 h3 ρ hρ
  obtain ⟨η, hη, N₀, hN₀⟩ := h3 ρ hρ
  refine ⟨η, hη, max 1 N₀, fun S hN hNC S1 S2 S3 hparts T hT hinj hel => ?_⟩
  have hS1 : 1 ≤ S.card := (one_le_max N₀).trans hN
  have hSN₀ : N₀ ≤ S.card := (le_max_right 1 N₀).trans hN
  obtain ⟨hcap, hch⟩ := h1 ρ hρ S T hinj hT
  have hpiv := h2 ρ hρ S T hS1 hinj hT
  exact hN₀ S hSN₀ hNC S1 S2 S3 hparts T hT hinj hel hcap hch hpiv

end OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R2
