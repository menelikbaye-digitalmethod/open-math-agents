import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R1_H2_R3

/-!
# Disjoint point-set union, incidence lower sum, and Cauchy-Schwarz bound (R2) for Erdos101.erdos_101.R3.H2.R2.H2.R1.H2.R3.H3

We reduce `Erdos101.erdos_101.R3.H2.R2.H2.R1.H2.R3.H3` into four hypotheses (`H1`, `H2`, `H3` proved; `H4` open):
- `H1`: Disjoint planar union additivity `(A ∪ B).card = A.card + B.card`.
- `H2`: Uniform lower-bound summation `k * I.card ≤ ∑ i ∈ I, f i`.
- `H3`: Finite Cauchy-Schwarz inequality `(∑ i ∈ I, f i) ^ 2 ≤ I.card * ∑ i ∈ I, (f i) ^ 2`.
- `H4`: `Erdos101.erdos_101.R3.H2.R2.H2.R1.H2.R3.H3` equipped with `H1`, `H2`, and `H3`.

Credit: @DPS0340
-/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R1_H2_R3_H3_R2

open EuclideanGeometry SimpleGraph
open scoped Classical
open Erdos101
open Finset
open MvPolynomial
open scoped BigOperators

/-- Disjoint planar union additivity `(A ∪ B).card = A.card + B.card`. -/
def H1 : Prop :=
  ∀ A B : Finset (EuclideanSpace ℝ (Fin 2)), Disjoint A B → (A ∪ B).card = A.card + B.card

/-- Uniform lower-bound summation `k * I.card ≤ ∑ i ∈ I, f i`. -/
def H2 : Prop :=
  ∀ (I : Finset ℕ) (f : ℕ → ℕ) (k : ℕ), (∀ i ∈ I, k ≤ f i) → k * I.card ≤ ∑ i ∈ I, f i

/-- Finite Cauchy-Schwarz inequality `(∑ i ∈ I, f i) ^ 2 ≤ I.card * ∑ i ∈ I, (f i) ^ 2`. -/
def H3 : Prop :=
  ∀ (I : Finset ℕ) (f : ℕ → ℝ), (∑ i ∈ I, f i) ^ 2 ≤ (I.card : ℝ) * ∑ i ∈ I, (f i) ^ 2

/-- Open core equipped with `H1`, `H2`, and `H3`. -/
def H4 : Prop :=
  (∀ A B : Finset (EuclideanSpace ℝ (Fin 2)), Disjoint A B → (A ∪ B).card = A.card + B.card) →
  (∀ (I : Finset ℕ) (f : ℕ → ℕ) (k : ℕ), (∀ i ∈ I, k ≤ f i) → k * I.card ≤ ∑ i ∈ I, f i) →
  (∀ (I : Finset ℕ) (f : ℕ → ℝ), (∑ i ∈ I, f i) ^ 2 ≤ (I.card : ℝ) * ∑ i ∈ I, (f i) ^ 2) →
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

end OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R1_H2_R3_H3_R2
