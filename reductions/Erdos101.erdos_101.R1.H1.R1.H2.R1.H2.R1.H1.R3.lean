import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R1

/-!
# Incidence upper summation, Cartesian pair product, and affine ray non-degeneracy (R3) for Erdos101.erdos_101.R1.H1.R1.H2.R1.H2.R1.H1

We reduce `Erdos101.erdos_101.R1.H1.R1.H2.R1.H2.R1.H1` into four hypotheses (`H1`, `H2`, `H3` proved; `H4` open):
- `H1`: Uniform upper-bound summation `∑ i ∈ I, f i ≤ M * I.card`.
- `H2`: Product cardinality `(U ×ˢ V).card = U.card * V.card` on planar point sets.
- `H3`: Affine displacement non-degeneracy `a ≠ b → c ≠ 0 → a + c • (b - a) ≠ a`.
- `H4`: `Erdos101.erdos_101.R1.H1.R1.H2.R1.H2.R1.H1` equipped with `H1`, `H2`, and `H3`.

Credit: @DPS0340
-/

namespace OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R1_H1_R3

open EuclideanGeometry MvPolynomial
open scoped Classical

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
    ∀ d : ℕ, ∃ m : ℕ, 0 < m ∧ ∃ e : ℕ,
        ∀ S V : Finset ℝ², V ⊆ S → NonCollinearFor 5 (S : Set ℝ²) →
        V.card ≤ Module.finrank ℝ (↥(restrictTotalDegree (Fin 2) ℝ e) →ₗ[ℝ] ℝ) →
        ∀ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 → F.totalDegree ≤ d →
        ∀ W : Finset (ℝ² × ℝ²), W ⊆ S ×ˢ S → m ≤ W.card →
        (∀ v ∈ W, (v.1 0 : ℝ) = v.2 0) →
        Set.InjOn Prod.fst (W : Set (ℝ² × ℝ²)) →
        Set.InjOn Prod.snd (W : Set (ℝ² × ℝ²)) →
        (∀ p ∈ V, eval (fun i => p i) F ≠ 0 ∧
          ∃ q ∈ S, eval (fun i => q i) F ≠ 0 ∧ p ≠ q ∧ ∀ v ∈ W,
            eval (fun i => v.1 i) F = 0 ∧ eval (fun i => v.2 i) F = 0 ∧
            ∃ w ∈ S, eval (fun i => w i) F = 0 ∧ w ≠ v.1 ∧ w ≠ v.2 ∧
              w ∉ line[ℝ,p,q] ∧ w ∈ line[ℝ,p,v.1] ∧ w ∈ line[ℝ,q,v.2] ∧
              line[ℝ,p,v.1] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
              line[ℝ,q,v.2] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
        ∃ G : MvPolynomial (Fin 2) ℝ, G ≠ 0 ∧ G.totalDegree ≤ e ∧
          ∀ p ∈ V, eval (fun i => p i) G = 0
  )

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4
  exact h4 h1 h2 h3

end OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R1_H1_R3
