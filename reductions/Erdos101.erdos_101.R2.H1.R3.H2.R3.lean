import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3

/-!
# Barycentric Ratio Parametrization, Cherry Energy, and Middle-Pivot Stars for `Erdos101.R2.H1.R3.H2`

We decompose the bounded triangle-ratio core `OMA.R_Erdos101_erdos_101_R2_H1_R3.H2`
into three unconditional algebraic and extremal combinatorics lemmas (`H1`, `H2`,
`H3`) and an enriched subsystem extraction goal (`H4`):

1. `H1` (barycentric ratio parametrization & collinear displacement law): on every
   triple `e = (x, y, z) ∈ T₀`, `1 + d(x, y) ≠ 0`, `a(x, z) * (1 + d(x, y)) = 1`,
   and `z - x = b(y, z) • (y - x)`.
2. `H2` (first-coordinate degree cap & cubic cherry energy): `ExplicitDisjoint T₀`
   caps every first-coordinate fiber at `|S|` and forces at least `η₀² |S|³`
   squared first-coordinate degrees via Cauchy–Schwarz.
3. `H3` (high-multiplicity middle-pivot star with injective left projection):
   some middle vertex `y₀ ∈ S` participates in at least `η₀ |S|` triples of `T₀`
   whose first-coordinate projection is cardinality-preserving.
4. `H4` (bounded-ratio subsystem extraction equipped with `H1`, `H2`, and `H3`).
-/

namespace OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R3

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles Finset
open scoped BigOperators Classical

/-- Barycentric `1 + d` parametrization and displacement identity along `T₀`. -/
def H1 : Prop :=
  ∀ (S : Finset ℝ²) (T₀ : Finset (S × S × S)) (a b d : S → S → ℝˣ),
    (∀ e ∈ T₀, (a e.1 e.2.2 : ℝ) + (b e.2.1 e.2.2 : ℝ) = 1 ∧
      (a e.1 e.2.2 : ℝ) • (e.1 : ℝ²) + (b e.2.1 e.2.2 : ℝ) • (e.2.1 : ℝ²) = (e.2.2 : ℝ²) ∧
      d e.1 e.2.1 = b e.2.1 e.2.2 / a e.1 e.2.2) →
    ∀ e ∈ T₀,
      (1 : ℝ) + (d e.1 e.2.1 : ℝ) ≠ 0 ∧
      (a e.1 e.2.2 : ℝ) * (1 + (d e.1 e.2.1 : ℝ)) = 1 ∧
      (e.2.2 : ℝ²) - (e.1 : ℝ²) = (b e.2.1 e.2.2 : ℝ) • ((e.2.1 : ℝ²) - (e.1 : ℝ²))

/-- First-coordinate fiber cap and Cauchy–Schwarz cubic cherry energy on `T₀`. -/
def H2 : Prop :=
  ∀ η₀ : ℝ, 0 < η₀ →
    ∀ (S : Finset ℝ²) (T₀ : Finset (S × S × S)),
      ExplicitDisjoint T₀ → η₀ * (S.card : ℝ) ^ 2 ≤ T₀.card →
      (∀ x : S, (T₀.filter (fun e => e.1 = x)).card ≤ S.card) ∧
      η₀ ^ 2 * (S.card : ℝ) ^ 3 ≤ ∑ x : S, ((T₀.filter (fun e => e.1 = x)).card : ℝ) ^ 2

/-- Existence of a linear-degree middle pivot `y₀` with bijective first-coordinate shadow. -/
def H3 : Prop :=
  ∀ η₀ : ℝ, 0 < η₀ →
    ∀ (S : Finset ℝ²) (T₀ : Finset (S × S × S)),
      1 ≤ S.card → ExplicitDisjoint T₀ → η₀ * (S.card : ℝ) ^ 2 ≤ T₀.card →
      ∃ y₀ : S,
        η₀ * S.card ≤ (T₀.filter (fun e => e.2.1 = y₀)).card ∧
        ((T₀.filter (fun e => e.2.1 = y₀)).image (fun e => e.1)).card =
          (T₀.filter (fun e => e.2.1 = y₀)).card

/-- Enriched bounded triangle-ratio subsystem extraction. -/
def H4 : Prop :=
  ∀ η₀ : ℝ, 0 < η₀ → ∃ k : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ T₀ : Finset (S × S × S), ExplicitDisjoint T₀ → η₀ * (S.card : ℝ) ^ 2 ≤ T₀.card →
      (T₀ : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
      (∀ e ∈ T₀, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
        line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    ∀ a b d : S → S → ℝˣ,
      (∀ e ∈ T₀, (a e.1 e.2.2 : ℝ) + (b e.2.1 e.2.2 : ℝ) = 1 ∧
        (a e.1 e.2.2 : ℝ) • (e.1 : ℝ²) + (b e.2.1 e.2.2 : ℝ) • (e.2.1 : ℝ²) = (e.2.2 : ℝ²) ∧
        d e.1 e.2.1 = b e.2.1 e.2.2 / a e.1 e.2.2) →
      (∀ e ∈ T₀,
        (1 : ℝ) + (d e.1 e.2.1 : ℝ) ≠ 0 ∧
        (a e.1 e.2.2 : ℝ) * (1 + (d e.1 e.2.1 : ℝ)) = 1 ∧
        (e.2.2 : ℝ²) - (e.1 : ℝ²) = (b e.2.1 e.2.2 : ℝ) • ((e.2.1 : ℝ²) - (e.1 : ℝ²))) →
      (∀ x : S, (T₀.filter (fun e => e.1 = x)).card ≤ S.card) →
      η₀ ^ 2 * (S.card : ℝ) ^ 3 ≤ ∑ x : S, ((T₀.filter (fun e => e.1 = x)).card : ℝ) ^ 2 →
      (∃ y₀ : S,
        η₀ * S.card ≤ (T₀.filter (fun e => e.2.1 = y₀)).card ∧
        ((T₀.filter (fun e => e.2.1 = y₀)).image (fun e => e.1)).card =
          (T₀.filter (fun e => e.2.1 = y₀)).card) →
      ∃ T : Finset (S × S × S), T ⊆ T₀ ∧ η * (S.card : ℝ) ^ 2 ≤ T.card ∧
        ∃ K : Finset ℝˣ, K.card ≤ k ∧ ∀ x y z, (∃ w, (x, y, w) ∈ T) →
          (∃ w, (x, w, z) ∈ T) → (∃ w, (w, y, z) ∈ T) → a x z * d x y / b y z ∈ K

lemma threshold_one_le (N : ℕ) : 1 ≤ max 1 N := le_max_left 1 N

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos101_erdos_101_R2_H1_R3.H2 := by
  intro h1 h2 h3 h4 η₀ hη₀
  obtain ⟨k, η, hη, N₀, hN₀⟩ := h4 η₀ hη₀
  refine ⟨k, η, hη, max 1 N₀, fun S hN hNC T₀ hED hcard hinj hel a b d habd => ?_⟩
  have hS1 : 1 ≤ S.card := (threshold_one_le N₀).trans hN
  have hSN₀ : N₀ ≤ S.card := (le_max_right 1 N₀).trans hN
  have hbary := h1 S T₀ a b d habd
  obtain ⟨hcap, hch⟩ := h2 η₀ hη₀ S T₀ hED hcard
  have hpiv := h3 η₀ hη₀ S T₀ hS1 hED hcard
  exact hN₀ S hSN₀ hNC T₀ hED hcard hinj hel a b d habd hbary hcap hch hpiv

end OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R3
