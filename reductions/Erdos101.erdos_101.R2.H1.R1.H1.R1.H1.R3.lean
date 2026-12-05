import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R1

/-!
# Steiner Four-Line Packing and Vertex-Star Incidence Reduction for `Erdos101.R2.H1.R1.H1.R1.H1`

We reduce the balanced first-barycentric triple extraction step
`OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1.H1` by materializing the finite family `A`
of four-point lines of `S` and equipping the open core with two unconditional
point-line invariants:

1. `H1`: Steiner pair-packing `12 |A| ≤ |S|² - |S|`.
2. `H2`: total incidence `∑_{p ∈ S} deg_A(p) = 4 |A|` and vertex-star cap `3 deg_A(p) ≤ |S| - 1`.
3. `H3`: balanced first-barycentric triple extraction equipped with `A`, `H1`, and `H2`.
-/

namespace OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R3

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles Finset
open scoped BigOperators Classical

/-- Steiner pair-packing bound for four-point lines of `S`. -/
def H1 : Prop :=
  ∀ (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)),
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    12 * A.card ≤ S.card * S.card - S.card

/-- Point-line incidence total and per-vertex star degree cap on `A`. -/
def H2 : Prop :=
  ∀ (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)),
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    (∑ p ∈ S, (A.filter (fun L => p ∈ L)).card = 4 * A.card) ∧
    (∀ p ∈ S, 3 * (A.filter (fun L => p ∈ L)).card ≤ S.card - 1)

/-- Balanced first-barycentric triple extraction equipped with Steiner and star invariants. -/
def H3 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ ρ : ℝ, 0 < ρ ∧ ∃ N : ℕ, ∀ S : Finset ℝ²,
    N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ A : Finset (AffineSubspace ℝ ℝ²),
      (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      δ * (S.card : ℝ) ^ 2 ≤ A.card →
      12 * A.card ≤ S.card * S.card - S.card →
      ∑ p ∈ S, (A.filter (fun L => p ∈ L)).card = 4 * A.card →
      (∀ p ∈ S, 3 * (A.filter (fun L => p ∈ L)).card ≤ S.card - 1) →
      ∃ T : Finset (S × S × S), ∃ a b : (S × S × S) → ℝˣ, (ExplicitDisjoint T ∧
        (T : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) ∧
        (∀ e ∈ T, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
          line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²)) ∧
        (∃ c : ℝ² → Fin 3, ∀ e ∈ T, c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2) ∧
        (∀ e ∈ T, (a e : ℝ) + (b e : ℝ) = 1 ∧
          (e.2.2 : ℝ²) = (a e : ℝ) • (e.1 : ℝ²) + (b e : ℝ) • (e.2.1 : ℝ²))) ∧
        ρ * (S.card : ℝ) ^ 2 ≤ T.card ∧ (∀ x i j, Relation.EqvGen (fun p q : ℝ² × ℝˣ =>
          ∃ e ∈ T, (e.2.2 : ℝ²) = p.1 ∧ (e.1 : ℝ²) = q.1 ∧ a e = q.2 / p.2)
          (x, i) (x, j) → i = j)

lemma four_lines_finite (S : Finset ℝ²) :
    (linesWithPointsFor 4 (S : Set ℝ²)).Finite := by
  apply Set.Finite.subset (((S ×ˢ S : Finset (ℝ² × ℝ²)).finite_toSet).image
    (fun pq : ℝ² × ℝ² => affineSpan ℝ {pq.1, pq.2}))
  rintro L ⟨⟨p, hp, q, hq, _, rfl⟩, -⟩
  exact ⟨(p, q), by simpa using ⟨hp, hq⟩, rfl⟩

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1.H1 := by
  intro h1 h2 h3 δ hδ
  obtain ⟨ρ, hρ, N, hN⟩ := h3 δ hδ
  refine ⟨ρ, hρ, N, fun S hn hNC hdense => ?_⟩
  have hfin := four_lines_finite S
  let A := hfin.toFinset
  have hfour : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
    fun L hL => hfin.mem_toFinset.mp hL
  have hcard : (linesWithPointsFor 4 (S : Set ℝ²)).ncard = A.card :=
    Set.ncard_eq_toFinset_card _ hfin
  rw [hcard] at hdense
  have hst := h1 S A hfour
  obtain ⟨hinc, hcap⟩ := h2 S A hfour
  exact hN S hn hNC A hfour hdense hst hinc hcap

end OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R3
