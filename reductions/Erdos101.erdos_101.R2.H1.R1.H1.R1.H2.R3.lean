import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R1

/-!
# Second-Coordinate Cherry Energy and Steiner Triple-Line Packing for `Erdos101.R2.H1.R1.H1.R1.H2`

We decompose `OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1.H2` via two unconditional
invariants:

1. `H1`: second-coordinate fiber cap `≤ |S|` and Cauchy–Schwarz cubic energy `≥ ρ² |S|³`.
2. `H2`: Steiner pair-packing `12 |A| ≤ |S|² - |S|`, yielding `12 |T| ≤ |S|² - |S|`
   via line-injectivity of `T`.
3. `H3`: affine-odds cycle-balance subsystem extraction equipped with `H1` and `12 |T| ≤ |S|² - |S|`.
-/

namespace OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H2_R3

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles Finset
open scoped BigOperators Classical

/-- Second-coordinate fiber cap and Cauchy–Schwarz cubic cherry energy on `T`. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ →
    ∀ (S : Finset ℝ²) (T : Finset (S × S × S)),
      (T : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
      δ * (S.card : ℝ) ^ 2 ≤ T.card →
      (∀ y : S, (T.filter (fun e => e.2.1 = y)).card ≤ S.card) ∧
      δ ^ 2 * (S.card : ℝ) ^ 3 ≤ ∑ y : S, ((T.filter (fun e => e.2.1 = y)).card : ℝ) ^ 2

/-- Steiner pair-packing bound for four-point lines of `S`. -/
def H2 : Prop :=
  ∀ (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)),
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    12 * A.card ≤ S.card * S.card - S.card

/-- Enriched affine-odds cycle-balance extraction equipped with second-coordinate cherry and Steiner cap. -/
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
    (∀ y : S, (T.filter (fun e => e.2.1 = y)).card ≤ S.card) →
    ρ ^ 2 * (S.card : ℝ) ^ 3 ≤ ∑ y : S, ((T.filter (fun e => e.2.1 = y)).card : ℝ) ^ 2 →
    12 * T.card ≤ S.card * S.card - S.card →
    ∃ U ⊆ T, η * (S.card : ℝ) ^ 2 ≤ U.card ∧ (∀ x i j, Relation.EqvGen (fun p q : ℝ² × ℝˣ =>
        ∃ e ∈ U, (e.1 : ℝ²) = p.1 ∧ (e.2.1 : ℝ²) = q.1 ∧ b e / a e = q.2 / p.2)
        (x, i) (x, j) → i = j)

lemma image_lines_four {S : Finset ℝ²} {T : Finset (S × S × S)}
    (hel : ∀ e ∈ T, line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    ∀ L ∈ T.image (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]),
      L ∈ linesWithPointsFor 4 (S : Set ℝ²) := by
  intro L hL
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hL
  exact hel e he

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1.H2 := by
  intro h1 h2 h3 ρ hρ
  obtain ⟨η, hη, N, hN⟩ := h3 ρ hρ
  refine ⟨η, hη, N, fun S hn hNC T a b hmarked hT hbal1 => ?_⟩
  obtain ⟨hcap, hch⟩ := h1 ρ hρ S T hmarked.2.1 hT
  let A := T.image (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)])
  have hAT : A.card = T.card := Finset.card_image_of_injOn hmarked.2.1
  have hst : 12 * T.card ≤ S.card * S.card - S.card := by
    rw [← hAT]
    exact h2 S A (image_lines_four (fun e he => (hmarked.2.2.1 e he).2.2.2))
  exact hN S hn hNC T a b hmarked hT hbal1 hcap hch hst

end OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H2_R3
