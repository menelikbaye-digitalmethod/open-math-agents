import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R2

namespace OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R2_H3_R2

open EuclideanGeometry MvPolynomial
open scoped Classical

def H1 : Prop :=
  ∀ n : ℕ, ∀ S : Finset ℝ², S.card ≤ n →
    ∀ T' : Finset (S × S × S),
      (T' : Set (S × S × S)).InjOn (fun t => line[ℝ, (t.1 : ℝ²), (t.2.1 : ℝ²)]) →
      T'.card ≤ S.card * S.card ∧ T'.card ≤ n ^ 2

def H2 : Prop :=
  ∀ S : Finset ℝ², ∀ T' : Finset (S × S × S),
    (∀ t ∈ T', (t.1 : ℝ²) 0 ≠ (t.2.1 : ℝ²) 0 ∧ (t.1 : ℝ²) 0 ≠ (t.2.2 : ℝ²) 0 ∧
      Collinear ℝ ({(t.1 : ℝ²), (t.2.1 : ℝ²), (t.2.2 : ℝ²)} : Set ℝ²)) →
    ∀ t ∈ T', (t.2.2 : ℝ²) ∈ line[ℝ, (t.1 : ℝ²), (t.2.1 : ℝ²)] ∧
      line[ℝ, (t.1 : ℝ²), (t.2.1 : ℝ²)] = line[ℝ, (t.1 : ℝ²), (t.2.2 : ℝ²)]

def H3 : Prop :=
  ∀ S : Finset ℝ², ∀ T' : Finset (S × S × S),
    (T' : Set (S × S × S)).InjOn (fun t => line[ℝ, (t.1 : ℝ²), (t.2.1 : ℝ²)]) →
    ∀ p : S, (T'.filter (fun t => t.1 = p)).card ≤ S.card

def H4 : Prop :=
  ∀ d : ℕ, ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
  ∀ S : Finset ℝ², S.card ≤ n →
  ∀ F : MvPolynomial (Fin 2) ℝ, Irreducible F → 2 ≤ F.totalDegree → F.totalDegree ≤ d →
  (∀ p ∈ S, eval (fun i => p i) F = 0) →
  ∀ T : Finset (S × S × S), δ * (n : ℝ) ^ 2 ≤ T.card →
  (T : Set (S × S × S)).InjOn (fun t => line[ℝ, (t.1 : ℝ²), (t.2.1 : ℝ²)]) →
  (∀ t ∈ T, (t.1 : ℝ²) 0 ≠ (t.2.1 : ℝ²) 0 ∧ (t.1 : ℝ²) 0 ≠ (t.2.2 : ℝ²) 0 ∧
    (t.2.1 : ℝ²) 0 ≠ (t.2.2 : ℝ²) 0 ∧ Collinear ℝ ({(t.1 : ℝ²), (t.2.1 : ℝ²), (t.2.2 : ℝ²)} : Set ℝ²)) →
  T.card ≤ S.card * S.card →
  (∀ p : S, (T.filter (fun t => t.1 = p)).card ≤ S.card) →
  (∀ t ∈ T, (t.2.2 : ℝ²) ∈ line[ℝ, (t.1 : ℝ²), (t.2.1 : ℝ²)]) →
  ∃ (e : ℝ² ≃ᵃ[ℝ] ℝ²) (r : ℝ) (α β γ f₁ f₂ f₃ : ℝ → ℝ), 0 < r ∧
  let I := Set.Ioo (-r) r
  ContinuousOn α I ∧ ContinuousOn β I ∧ ContinuousOn γ I ∧
  ContinuousOn f₁ I ∧ ContinuousOn f₂ I ∧ ContinuousOn f₃ I ∧
  Set.InjOn f₁ I ∧ Set.InjOn f₂ I ∧ Set.InjOn f₃ I ∧
  (∀ x ∈ I, α x < β x ∧ β x < γ x) ∧
  (∀ x ∈ I, eval (fun i => e.symm !₂[x, α x] i) F = 0 ∧
    eval (fun i => e.symm !₂[x, β x] i) F = 0 ∧ eval (fun i => e.symm !₂[x, γ x] i) F = 0) ∧
  (∀ L : AffineSubspace ℝ ℝ², ∀ a b q : ℝ², a ≠ b → a ∈ L → b ∈ L → q ∈ L →
    ∀ u ∈ I, ∀ v ∈ I, ∀ y ∈ I,
    ¬ ((a = !₂[u, α u] ∧ b = !₂[v, α v] ∧ (q = !₂[y, β y] ∨ q = !₂[y, γ y])) ∨
       (a = !₂[u, β u] ∧ b = !₂[v, β v] ∧ (q = !₂[y, α y] ∨ q = !₂[y, γ y])) ∨
       (a = !₂[u, γ u] ∧ b = !₂[v, γ v] ∧ (q = !₂[y, α y] ∨ q = !₂[y, β y])))) ∧
  (∀ u ∈ I, ∀ v ∈ I, ∀ w ∈ I,
    Collinear ℝ ({!₂[u, α u], !₂[v, β v], !₂[w, γ w]} : Set ℝ²) ↔ f₁ u + f₂ v + f₃ w = 0)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R2.H3 := by
  intro h1 h2 h3 h4 d δ hδ
  obtain ⟨N, hN⟩ := h4 d δ hδ
  refine ⟨N, fun n hn S hSn F hFi hF2 hFd hFS hBez T hTcard hinj hT _ _ => ?_⟩
  obtain ⟨hcap, _⟩ := h1 n S hSn T hinj
  have hlin := h2 S T (fun t ht => ⟨(hT t ht).1, (hT t ht).2.1, (hT t ht).2.2.2⟩)
  exact hN n hn S hSn F hFi hF2 hFd hFS T hTcard hinj hT hcap (h3 S T hinj) (fun t ht => (hlin t ht).1)

end OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R2_H3_R2
