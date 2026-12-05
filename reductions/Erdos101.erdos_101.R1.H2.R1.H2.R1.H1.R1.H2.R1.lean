import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R1

namespace OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R1_H2_R1

open EuclideanGeometry MvPolynomial
open scoped Classical Polynomial

def H1 : Prop :=
  ∀ S : Finset ℝ², ∀ F G H : MvPolynomial (Fin 2) ℝ,
    ∀ T : Finset (S × S × S),
      (∀ t ∈ T, eval (fun i => (t.1 : ℝ²) i) F = 0 ∧ eval (fun i => (t.2.1 : ℝ²) i) G = 0 ∧
        eval (fun i => (t.2.2 : ℝ²) i) H = 0 ∧ (t.1 : ℝ²) 0 ≠ (t.2.1 : ℝ²) 0 ∧
        (t.1 : ℝ²) 0 ≠ (t.2.2 : ℝ²) 0 ∧ (t.2.1 : ℝ²) 0 ≠ (t.2.2 : ℝ²) 0) →
      ∀ t ∈ T, (t.1 : ℝ²) ≠ t.2.1 ∧ (t.1 : ℝ²) ≠ t.2.2 ∧ (t.2.1 : ℝ²) ≠ t.2.2 ∧
        eval (fun i => (t.1 : ℝ²) i) F = 0 ∧ eval (fun i => (t.2.1 : ℝ²) i) G = 0 ∧
        eval (fun i => (t.2.2 : ℝ²) i) H = 0

def H2 : Prop :=
  ∀ S : Finset ℝ², ∀ T' : Finset (S × S × S),
    (∀ t ∈ T', (t.1 : ℝ²) 0 ≠ (t.2.1 : ℝ²) 0 ∧ (t.1 : ℝ²) 0 ≠ (t.2.2 : ℝ²) 0 ∧
      (t.2.1 : ℝ²) 0 ≠ (t.2.2 : ℝ²) 0 ∧
      Collinear ℝ ({(t.1 : ℝ²), (t.2.1 : ℝ²), (t.2.2 : ℝ²)} : Set ℝ²)) →
    ∀ t ∈ T', ∃ r : ℝ, r ≠ 0 ∧ r ≠ 1 ∧
      (t.2.2 : ℝ²) = (1 - r) • (t.1 : ℝ²) + r • (t.2.1 : ℝ²) ∧
      r = ((t.2.2 : ℝ²) 0 - (t.1 : ℝ²) 0) / ((t.2.1 : ℝ²) 0 - (t.1 : ℝ²) 0)

def H3 : Prop :=
  ∀ S : Finset ℝ², ∀ T' : Finset (S × S × S),
    (∀ t ∈ T', (t.1 : ℝ²) 0 ≠ (t.2.1 : ℝ²) 0 ∧
      Collinear ℝ ({(t.1 : ℝ²), (t.2.1 : ℝ²), (t.2.2 : ℝ²)} : Set ℝ²)) →
    ∀ t ∈ T', ((t.2.2 : ℝ²) 1 - (t.1 : ℝ²) 1) * ((t.2.1 : ℝ²) 0 - (t.1 : ℝ²) 0) =
      ((t.2.1 : ℝ²) 1 - (t.1 : ℝ²) 1) * ((t.2.2 : ℝ²) 0 - (t.1 : ℝ²) 0)

def H4 : Prop :=
  ∀ d : ℕ, ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ S : Finset ℝ², S.card ≤ n →
  ∀ F G H : MvPolynomial (Fin 2) ℝ, Irreducible F → Irreducible G → Irreducible H →
  2 ≤ F.totalDegree → 2 ≤ G.totalDegree → 2 ≤ H.totalDegree →
  F.totalDegree ≤ d → G.totalDegree ≤ d → H.totalDegree ≤ d →
  ∀ T : Finset (S × S × S), δ * (n : ℝ)^2 ≤ T.card →
  (T : Set (S × S × S)).InjOn (fun t => line[ℝ, (t.1 : ℝ²), (t.2.1 : ℝ²)]) →
  (∀ t ∈ T, eval (fun i => (t.1 : ℝ²) i) F = 0 ∧ eval (fun i => (t.2.1 : ℝ²) i) G = 0 ∧
    eval (fun i => (t.2.2 : ℝ²) i) H = 0 ∧ (t.1 : ℝ²) 0 ≠ (t.2.1 : ℝ²) 0 ∧
    (t.1 : ℝ²) 0 ≠ (t.2.2 : ℝ²) 0 ∧ (t.2.1 : ℝ²) 0 ≠ (t.2.2 : ℝ²) 0 ∧
    (t.1 : ℝ²) 1 ≠ (t.2.1 : ℝ²) 1 ∧ Collinear ℝ ({(t.1 : ℝ²), (t.2.1 : ℝ²), (t.2.2 : ℝ²)} : Set ℝ²)) →
  (∀ t ∈ T, (t.1 : ℝ²) ≠ t.2.1 ∧ (t.1 : ℝ²) ≠ t.2.2 ∧ (t.2.1 : ℝ²) ≠ t.2.2 ∧
    (∃ r : ℝ, r ≠ 0 ∧ r ≠ 1 ∧ (t.2.2 : ℝ²) = (1 - r) • (t.1 : ℝ²) + r • (t.2.1 : ℝ²)) ∧
    ((t.2.2 : ℝ²) 1 - (t.1 : ℝ²) 1) * ((t.2.1 : ℝ²) 0 - (t.1 : ℝ²) 0) = ((t.2.1 : ℝ²) 1 - (t.1 : ℝ²) 1) * ((t.2.2 : ℝ²) 0 - (t.1 : ℝ²) 0)) →
  ∃ (e : ℝ² ≃ᵃ[ℝ] ℝ²) (r : ℝ) (α β γ f₁ f₂ f₃ : ℝ → ℝ), 0 < r ∧
  let I := Set.Ioo (-r) r
  ContinuousOn α I ∧ ContinuousOn β I ∧ ContinuousOn γ I ∧
  ContinuousOn f₁ I ∧ ContinuousOn f₂ I ∧ ContinuousOn f₃ I ∧
  Set.InjOn f₁ I ∧ Set.InjOn f₂ I ∧ Set.InjOn f₃ I ∧ (∀ x ∈ I, α x < β x ∧ β x < γ x) ∧
  (∀ x ∈ I, eval (fun i => e.symm !₂[x, α x] i) F = 0 ∧
    eval (fun i => e.symm !₂[x, β x] i) G = 0 ∧ eval (fun i => e.symm !₂[x, γ x] i) H = 0) ∧
  (∀ L : AffineSubspace ℝ ℝ², ∀ a b q : ℝ², a ≠ b → a ∈ L → b ∈ L → q ∈ L →
    ∀ u ∈ I, ∀ v ∈ I, ∀ y ∈ I,
    ¬ ((a = !₂[u, α u] ∧ b = !₂[v, α v] ∧ (q = !₂[y, β y] ∨ q = !₂[y, γ y])) ∨
       (a = !₂[u, β u] ∧ b = !₂[v, β v] ∧ (q = !₂[y, α y] ∨ q = !₂[y, γ y])) ∨
       (a = !₂[u, γ u] ∧ b = !₂[v, γ v] ∧ (q = !₂[y, α y] ∨ q = !₂[y, β y])))) ∧
  (∀ u ∈ I, ∀ v ∈ I, ∀ w ∈ I,
    Collinear ℝ ({!₂[u, α u], !₂[v, β v], !₂[w, γ w]} : Set ℝ²) ↔ f₁ u + f₂ v + f₃ w = 0)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 h3 h4 d δ hδ
  obtain ⟨N, hN⟩ := h4 d δ hδ
  refine ⟨N, fun n hn S hSn F G H hFi hGi hHi hF2 hG2 hH2 hFd hGd hHd T hTcard hinj hT => ?_⟩
  have hd := h1 S F G H T (fun t ht => ⟨(hT t ht).1, (hT t ht).2.1, (hT t ht).2.2.1, (hT t ht).2.2.2.1, (hT t ht).2.2.2.2.1, (hT t ht).2.2.2.2.2.1⟩)
  have hb := h2 S T (fun t ht => ⟨(hT t ht).2.2.2.1, (hT t ht).2.2.2.2.1, (hT t ht).2.2.2.2.2.1, (hT t ht).2.2.2.2.2.2.2⟩)
  have hs := h3 S T (fun t ht => ⟨(hT t ht).2.2.2.1, (hT t ht).2.2.2.2.2.2.2⟩)
  refine hN n hn S hSn F G H hFi hGi hHi hF2 hG2 hH2 hFd hGd hHd T hTcard hinj hT fun t ht => ?_
  obtain ⟨h12, h13, h23, _, _, _⟩ := hd t ht
  obtain ⟨r, hr0, hr1, hlin, _⟩ := hb t ht
  exact ⟨h12, h13, h23, ⟨r, hr0, hr1, hlin⟩, hs t ht⟩

end OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R1_H2_R1
