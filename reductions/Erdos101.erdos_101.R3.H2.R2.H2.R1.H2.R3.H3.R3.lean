import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R1_H2_R3

/-!
# Incidence upper summation, Cartesian pair product, and affine ray non-degeneracy (R3) for Erdos101.erdos_101.R3.H2.R2.H2.R1.H2.R3.H3

We reduce `Erdos101.erdos_101.R3.H2.R2.H2.R1.H2.R3.H3` into four hypotheses (`H1`, `H2`, `H3` proved; `H4` open):
- `H1`: Uniform upper-bound summation `∑ i ∈ I, f i ≤ M * I.card`.
- `H2`: Product cardinality `(U ×ˢ V).card = U.card * V.card` on planar point sets.
- `H3`: Affine displacement non-degeneracy `a ≠ b → c ≠ 0 → a + c • (b - a) ≠ a`.
- `H4`: `Erdos101.erdos_101.R3.H2.R2.H2.R1.H2.R3.H3` equipped with `H1`, `H2`, and `H3`.

Credit: @DPS0340
-/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R1_H2_R3_H3_R3

open EuclideanGeometry SimpleGraph
open scoped Classical
open Erdos101
open Finset
open MvPolynomial
open scoped BigOperators

/-- Uniform upper-bound summation `∑ i ∈ I, f i ≤ M * I.card`. -/
def H1 : Prop :=
  ∀ (I : Finset ℕ) (f : ℕ → ℕ) (M : ℕ), (∀ i ∈ I, f i ≤ M) → ∑ i ∈ I, f i ≤ M * I.card

/-- Product cardinality `(U ×ˢ V).card = U.card * V.card` on planar point sets. -/
def H2 : Prop :=
  ∀ U V : Finset (EuclideanSpace ℝ (Fin 2)), (U ×ˢ V).card = U.card * V.card

/-- Affine displacement non-degeneracy `a ≠ b → c ≠ 0 → a + c • (b - a) ≠ a`. -/
def H3 : Prop :=
  ∀ (a b : EuclideanSpace ℝ (Fin 2)), a ≠ b → ∀ c : ℝ, c ≠ 0 → a + c • (b - a) ≠ a

/-- Open core equipped with `H1`, `H2`, and `H3`. -/
def H4 : Prop :=
  (∀ (I : Finset ℕ) (f : ℕ → ℕ) (M : ℕ), (∀ i ∈ I, f i ≤ M) → ∑ i ∈ I, f i ≤ M * I.card) →
  (∀ U V : Finset (EuclideanSpace ℝ (Fin 2)), (U ×ˢ V).card = U.card * V.card) →
  (∀ (a b : EuclideanSpace ℝ (Fin 2)), a ≠ b → ∀ c : ℝ, c ≠ 0 → a + c • (b - a) ≠ a) →
  (
    (∀ (T B : Finset ℝ²) (L4 : Finset (AffineSubspace ℝ ℝ²)),
      (∀ L ∈ L4, L ∈ linesWithPointsFor 4 (T : Set ℝ²)) →
      (L4.filter (fun L => ∃ b ∈ B, b ∈ L)).card ≤ B.card * T.card) →
      (∀ (d : ℕ) (F : MvPolynomial (Fin 2) ℝ), F.totalDegree ≤ d →
      ∀ (p₀ v : ℝ²) (t₀ : ℝ), MvPolynomial.eval (fun i => p₀ i + t₀ * v i) F ≠ 0 →
      ∀ R : Finset ℝ, (R.filter (fun t : ℝ => MvPolynomial.eval (fun i => p₀ i + t * v i) F = 0)).card ≤ d) →
      (
        ∀ s C : ℕ, 0 < s → ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
          NonCollinearFor 5 (T : Set ℝ²) → B ⊆ T → B.card ^ 2 ≤ C * T.card →
          (∀ p ∈ T, p ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
              a ≠ b ∧ c ≠ d ∧ line[ℝ,a,b] ≠ line[ℝ,c,d] ∧
              p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d]) →
          (∀ G ⊆ B,
            let U := T.filter fun p => ¬ (p ∈ G ∨ ∃ a ∈ G, ∃ b ∈ G, ∃ c ∈ G, ∃ d ∈ G,
              a ≠ b ∧ c ≠ d ∧ line[ℝ,a,b] ≠ line[ℝ,c,d] ∧
              p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d])
            (∀ L ∈ linesWithPointsFor 4 (T : Set ℝ²),
            3 ≤ ((T.filter fun p => p ∈ L).filter (fun p => p ∉ U)).card →
            ∃ a ∈ G, ∃ b ∈ G, a ≠ b ∧ line[ℝ,a,b] = L) →
            T.card ^ 2 ≤ s * U.card ^ 2) →
          ∃ (G : SimpleGraph T) (D : Finset (Finset T)),
            (∀ L ∈ linesWithPointsFor 4 (T : Set ℝ²), ∃ A ∈ D,
              A ∈ G.cliqueFinset 3 ∧ ∀ p ∈ A, (p : ℝ²) ∈ L) ∧
            D.card ≤ (linesWithPointsFor 4 (T : Set ℝ²)).ncard ∧
            (((G.cliqueFinset 3 \ D).card : ℝ) < η * (T.card : ℝ)^3)
      )
  )

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R1_H2_R3.H3 := by
  intro h1 h2 h3 h4
  exact h4 h1 h2 h3

end OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R1_H2_R3_H3_R3
