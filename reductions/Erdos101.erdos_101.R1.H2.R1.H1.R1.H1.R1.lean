import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R1
import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Reduction of single-curve surface extraction via vertical-tangent and singular-locus pruning

We split `OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R1.H1` into two clean stages:
1. `H1`: Pruning triples that touch the singular or vertical-tangent locus `{∂F/∂y = 0}`
   on an irreducible plane curve `F` (`2 ≤ deg F ≤ d`), retaining at least `(δ / 2) * n^2`
   triples whose three points all satisfy `(∂F/∂y)(p) ≠ 0` (so the implicit function theorem
   applies at every point of every triple).
2. `H2`: Elekes-Szabó surface extraction on the smooth non-vertical-tangent locus
   `{F = 0, ∂F/∂y ≠ 0}`.
-/

namespace OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R1

open EuclideanGeometry MvPolynomial
open scoped Classical Polynomial

/-- Pruning singular and vertical-tangent points: on an irreducible plane curve of degree
`2 ≤ deg F ≤ d`, removing all triples incident to `{∂F/∂y = 0}` retains at least half of
any quadratic-density family of non-vertical collinear triples on distinct lines. -/
def H1 : Prop :=
  ∀ d : ℕ, ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ S : Finset ℝ², S.card ≤ n →
      ∀ F : MvPolynomial (Fin 2) ℝ, Irreducible F → 2 ≤ F.totalDegree → F.totalDegree ≤ d →
        (∀ p ∈ S, eval (fun i => p i) F = 0) →
        ∀ T : Finset (S × S × S), δ * (n : ℝ) ^ 2 ≤ T.card →
          (T : Set (S × S × S)).InjOn (fun t => line[ℝ, (t.1 : ℝ²), (t.2.1 : ℝ²)]) →
          (∀ t ∈ T, (t.1 : ℝ²) 0 ≠ (t.2.1 : ℝ²) 0 ∧ (t.1 : ℝ²) 0 ≠ (t.2.2 : ℝ²) 0 ∧
            (t.2.1 : ℝ²) 0 ≠ (t.2.2 : ℝ²) 0 ∧
            Collinear ℝ ({(t.1 : ℝ²), (t.2.1 : ℝ²), (t.2.2 : ℝ²)} : Set ℝ²)) →
          ∃ T' ⊆ T, (δ / 2) * (n : ℝ) ^ 2 ≤ T'.card ∧
            ∀ t ∈ T',
              eval (fun i => (t.1 : ℝ²) i) (pderiv 1 F) ≠ 0 ∧
              eval (fun i => (t.2.1 : ℝ²) i) (pderiv 1 F) ≠ 0 ∧
              eval (fun i => (t.2.2 : ℝ²) i) (pderiv 1 F) ≠ 0

/-- Surface-theorem extraction on the smooth non-vertical-tangent locus `{F = 0, ∂F/∂y ≠ 0}`. -/
def H2 : Prop :=
  ∀ d : ℕ, ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ S : Finset ℝ², S.card ≤ n →
      ∀ F : MvPolynomial (Fin 2) ℝ, Irreducible F → 2 ≤ F.totalDegree → F.totalDegree ≤ d →
        (∀ p ∈ S, eval (fun i => p i) F = 0) →
        ∀ T' : Finset (S × S × S), δ * (n : ℝ) ^ 2 ≤ T'.card →
          (T' : Set (S × S × S)).InjOn (fun t => line[ℝ, (t.1 : ℝ²), (t.2.1 : ℝ²)]) →
          (∀ t ∈ T', (t.1 : ℝ²) 0 ≠ (t.2.1 : ℝ²) 0 ∧ (t.1 : ℝ²) 0 ≠ (t.2.2 : ℝ²) 0 ∧
            (t.2.1 : ℝ²) 0 ≠ (t.2.2 : ℝ²) 0 ∧
            Collinear ℝ ({(t.1 : ℝ²), (t.2.1 : ℝ²), (t.2.2 : ℝ²)} : Set ℝ²) ∧
            eval (fun i => (t.1 : ℝ²) i) (pderiv 1 F) ≠ 0 ∧
            eval (fun i => (t.2.1 : ℝ²) i) (pderiv 1 F) ≠ 0 ∧
            eval (fun i => (t.2.2 : ℝ²) i) (pderiv 1 F) ≠ 0) →
          ∃ (e : ℝ² ≃ᵃ[ℝ] ℝ²) (r : ℝ) (α β γ f₁ f₂ f₃ : ℝ → ℝ),
            0 < r ∧
            let I := Set.Ioo (-r) r
            ContinuousOn α I ∧ ContinuousOn β I ∧ ContinuousOn γ I ∧
            ContinuousOn f₁ I ∧ ContinuousOn f₂ I ∧ ContinuousOn f₃ I ∧
            Set.InjOn f₁ I ∧ Set.InjOn f₂ I ∧ Set.InjOn f₃ I ∧
            (∀ x ∈ I, α x < β x ∧ β x < γ x) ∧
            (∀ x ∈ I,
              eval (fun i => e.symm !₂[x, α x] i) F = 0 ∧
              eval (fun i => e.symm !₂[x, β x] i) F = 0 ∧
              eval (fun i => e.symm !₂[x, γ x] i) F = 0) ∧
            (∀ L : AffineSubspace ℝ ℝ², ∀ p₁ p₂ q : ℝ², p₁ ≠ p₂ → p₁ ∈ L → p₂ ∈ L → q ∈ L →
              ∀ x₁ ∈ I, ∀ x₂ ∈ I, ∀ y ∈ I,
                ¬ ((p₁ = !₂[x₁, α x₁] ∧ p₂ = !₂[x₂, α x₂] ∧ (q = !₂[y, β y] ∨ q = !₂[y, γ y])) ∨
                   (p₁ = !₂[x₁, β x₁] ∧ p₂ = !₂[x₂, β x₂] ∧ (q = !₂[y, α y] ∨ q = !₂[y, γ y])) ∨
                   (p₁ = !₂[x₁, γ x₁] ∧ p₂ = !₂[x₂, γ x₂] ∧ (q = !₂[y, α y] ∨ q = !₂[y, β y])))) ∧
            (∀ x₁ ∈ I, ∀ x₂ ∈ I, ∀ x₃ ∈ I,
              Collinear ℝ ({!₂[x₁, α x₁], !₂[x₂, β x₂], !₂[x₃, γ x₃]} : Set ℝ²) ↔
                f₁ x₁ + f₂ x₂ + f₃ x₃ = 0)

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R1.H1 := by
  classical
  intro h1 h2 d δ hδ
  obtain ⟨N₁, hPrune⟩ := h1 d δ hδ
  obtain ⟨N₂, hSurf⟩ := h2 d (δ / 2) (by linarith)
  refine ⟨max N₁ N₂, ?_⟩
  intro n hn S hS F hF hdeg₂ hdegd hvan T hT hInj hTri
  obtain ⟨T', hsub, hT', hsmooth⟩ :=
    hPrune n ((le_max_left ..).trans hn) S hS F hF hdeg₂ hdegd hvan T hT hInj hTri
  refine hSurf n ((le_max_right ..).trans hn) S hS F hF hdeg₂ hdegd hvan T' hT'
    (hInj.mono (Finset.coe_subset.mpr hsub)) ?_
  intro t ht
  obtain ⟨h01, h02, h12, hcol⟩ := hTri t (hsub ht)
  obtain ⟨hs1, hs2, hs3⟩ := hsmooth t ht
  exact ⟨h01, h02, h12, hcol, hs1, hs2, hs3⟩

end OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R1
