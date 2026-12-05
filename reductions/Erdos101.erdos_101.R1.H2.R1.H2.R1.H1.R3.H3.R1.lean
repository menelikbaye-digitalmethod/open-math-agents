import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R3
import Mathlib

/-!
# Counting triples with distinct first lines (`R1.H2.R1.H2.R1.H1.R3.H3.R1`)

`H1` is a counting lemma: if a family `T` of triples of points of `S` is injective under
`t ↦ line[t.1, t.2.1]`, then it is injective under `t ↦ (t.1, t.2.1)`, so `T.card ≤ S.card ^ 2`.

`H2` is the step with this bound for its triple family `T2` as an additional premise
(together with the density assumption it forces the family to be genuinely quadratic in
`S.card`). The glue discharges the premise from `H1`.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R3_H3_R1

open EuclideanGeometry MvPolynomial
open scoped BigOperators Classical

/-- A family of triples with pairwise distinct first lines has at most `S.card ^ 2` members. -/
def H1 : Prop :=
  ∀ (S : Finset ℝ²) (T : Finset (S × S × S)),
    (T : Set (S × S × S)).InjOn (fun t => line[ℝ, (t.1 : ℝ²), (t.2.1 : ℝ²)]) →
    T.card ≤ S.card ^ 2

/-- The step with the counting bound as a premise. -/
def H2 : Prop :=
  let ev (p : ℝ²) (P : MvPolynomial (Fin 2) ℝ) := eval (fun i => p i) P
  let g (f : ℝ → ℝ) (x : ℝ) : ℝ² := !₂[x, f x]
  ∀ d : ℕ, ∀ ρ : ℝ, 0 < ρ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ S V1 V2 V3 : Finset ℝ², S.card ≤ n →
    V1 ⊆ S → V2 ⊆ S → V3 ⊆ S → Disjoint V1 V2 → Disjoint V1 V3 → Disjoint V2 V3 →
    ∀ F G H : MvPolynomial (Fin 2) ℝ, Irreducible F → Irreducible G → Irreducible H →
      2 ≤ F.totalDegree → 2 ≤ G.totalDegree → 2 ≤ H.totalDegree →
      F.totalDegree ≤ d → G.totalDegree ≤ d → H.totalDegree ≤ d →
      ∀ T2 : Finset (S × S × S), ρ * (n : ℝ) ^ 2 ≤ (T2.card : ℝ) →
        (T2 : Set (S × S × S)).InjOn (fun t => line[ℝ, (t.1 : ℝ²), (t.2.1 : ℝ²)]) →
        T2.card ≤ S.card ^ 2 →
        (∀ t ∈ T2, (t.1 : ℝ²) ∈ V1 ∧ (t.2.1 : ℝ²) ∈ V2 ∧ (t.2.2 : ℝ²) ∈ V3 ∧
          ev t.1 F = 0 ∧ ev t.2.1 G = 0 ∧ ev t.2.2 H = 0 ∧
          (t.1 : ℝ²) 0 ≠ (t.2.1 : ℝ²) 0 ∧ (t.1 : ℝ²) 0 ≠ (t.2.2 : ℝ²) 0 ∧ (t.2.1 : ℝ²) 0 ≠ (t.2.2 : ℝ²) 0 ∧
          (t.1 : ℝ²) 1 ≠ (t.2.1 : ℝ²) 1 ∧ (t.1 : ℝ²) 1 ≠ (t.2.2 : ℝ²) 1 ∧ (t.2.1 : ℝ²) 1 ≠ (t.2.2 : ℝ²) 1 ∧
          Collinear ℝ ({(t.1 : ℝ²), (t.2.1 : ℝ²), (t.2.2 : ℝ²)} : Set ℝ²)) →
        ∃ (e : ℝ² ≃ᵃ[ℝ] ℝ²) (r : ℝ) (α β γ f₁ f₂ f₃ : ℝ → ℝ), 0 < r ∧ let I := Set.Ioo (-r) r
          let C := fun h => ContinuousOn h I
          C α ∧ C β ∧ C γ ∧ C f₁ ∧ C f₂ ∧ C f₃ ∧ Set.InjOn f₁ I ∧ Set.InjOn f₂ I ∧ Set.InjOn f₃ I ∧
          (∀ x ∈ I, α x < β x ∧ β x < γ x) ∧
          (∀ x ∈ I, ev (e.symm (g α x)) F = 0 ∧ ev (e.symm (g β x)) G = 0 ∧ ev (e.symm (g γ x)) H = 0) ∧
          (∀ L : AffineSubspace ℝ ℝ², ∀ p₁ p₂ q : ℝ², p₁ ≠ p₂ → p₁ ∈ L → p₂ ∈ L → q ∈ L →
            ∀ x₁ ∈ I, ∀ x₂ ∈ I, ∀ y ∈ I,
              ¬ ((p₁ = g α x₁ ∧ p₂ = g α x₂ ∧ (q = g β y ∨ q = g γ y)) ∨
                 (p₁ = g β x₁ ∧ p₂ = g β x₂ ∧ (q = g α y ∨ q = g γ y)) ∨
                 (p₁ = g γ x₁ ∧ p₂ = g γ x₂ ∧ (q = g α y ∨ q = g β y)))) ∧
          (∀ x₁ ∈ I, ∀ x₂ ∈ I, ∀ x₃ ∈ I,
            Collinear ℝ ({g α x₁, g β x₂, g γ x₃} : Set ℝ²) ↔ f₁ x₁ + f₂ x₂ + f₃ x₃ = 0)

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R3.H3 := by
  intro h1 h2
  unfold OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R3.H3
  unfold H2 at h2
  intro ev g d δ hδ
  obtain ⟨N, hN⟩ := h2 d δ hδ
  exact ⟨N, fun n hn S V1 V2 V3 hSn hV1 hV2 hV3 hd12 hd13 hd23 F G H hF hG hH hF2 hG2 hH2 hFd hGd hHd T2 hT hinj hprop =>
    hN n hn S V1 V2 V3 hSn hV1 hV2 hV3 hd12 hd13 hd23 F G H hF hG hH hF2 hG2 hH2 hFd hGd hHd T2 hT hinj (h1 S T2 hinj) hprop⟩

end OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R3_H3_R1
