import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R1

/-!
# Simultaneous Smooth Non-Vertical Pruning and Triple-Projection Core Peeling

Reduces `OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R1.H1` (mixed-component Elekes-Szabó surface
extraction) into three stages:
1. `H1`: Simultaneous vertical-tangent and singular-locus pruning on `(F, G, H)`, excising
   triples touching `{∂F/∂y = 0}`, `{∂G/∂y = 0}`, or `{∂H/∂y = 0}` while retaining `(δ / 2) * n^2`
   smooth non-vertical triples.
2. `H2`: Iterative minimum-degree core peeling across all three coordinate projections of `T`,
   retaining `(ρ / 2) * n^2` triples while guaranteeing every active point in each of the three
   projection sets participates in at least `(ρ / 6) * n` surviving triples.
3. `H3`: Mixed-component surface extraction for smooth non-vertical, projection-regularized
   triple families.
-/

-- Credit: @DPS0340

namespace OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R2

open EuclideanGeometry MvPolynomial
open scoped BigOperators Classical

/-- Simultaneous vertical-tangent and singular-locus pruning across three nonlinear
irreducible plane curves `F, G, H`. -/
def H1 : Prop :=
  ∀ d : ℕ, ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ S : Finset ℝ², S.card ≤ n →
      ∀ F G H : MvPolynomial (Fin 2) ℝ,
        Irreducible F → Irreducible G → Irreducible H →
        2 ≤ F.totalDegree → 2 ≤ G.totalDegree → 2 ≤ H.totalDegree →
        F.totalDegree ≤ d → G.totalDegree ≤ d → H.totalDegree ≤ d →
        ∀ T : Finset (S × S × S), δ * (n : ℝ) ^ 2 ≤ (T.card : ℝ) →
          (T : Set (S × S × S)).InjOn (fun t => line[ℝ, (t.1 : ℝ²), (t.2.1 : ℝ²)]) →
          (∀ t ∈ T, eval (fun i => (t.1 : ℝ²) i) F = 0 ∧
            eval (fun i => (t.2.1 : ℝ²) i) G = 0 ∧
            eval (fun i => (t.2.2 : ℝ²) i) H = 0 ∧
            (t.1 : ℝ²) 0 ≠ (t.2.1 : ℝ²) 0 ∧ (t.1 : ℝ²) 0 ≠ (t.2.2 : ℝ²) 0 ∧
            (t.2.1 : ℝ²) 0 ≠ (t.2.2 : ℝ²) 0 ∧
            Collinear ℝ ({(t.1 : ℝ²), (t.2.1 : ℝ²), (t.2.2 : ℝ²)} : Set ℝ²)) →
          ∃ T1 ⊆ T, (δ / 2) * (n : ℝ) ^ 2 ≤ (T1.card : ℝ) ∧
            ∀ t ∈ T1,
              eval (fun i => (t.1 : ℝ²) i) (pderiv 1 F) ≠ 0 ∧
              eval (fun i => (t.2.1 : ℝ²) i) (pderiv 1 G) ≠ 0 ∧
              eval (fun i => (t.2.2 : ℝ²) i) (pderiv 1 H) ≠ 0

/-- Iterative minimum-degree core peeling across all three coordinate slots of a dense
triple family `T ⊆ S × S × S`. -/
def H2 : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∀ n : ℕ, ∀ S : Finset ℝ², S.card ≤ n →
    ∀ T : Finset (S × S × S), ρ * (n : ℝ) ^ 2 ≤ (T.card : ℝ) →
      ∃ T2 ⊆ T, (ρ / 2) * (n : ℝ) ^ 2 ≤ (T2.card : ℝ) ∧
        (∀ t ∈ T2,
          (ρ / 6) * (n : ℝ) ≤ ((T2.filter (fun u => u.1 = t.1)).card : ℝ) ∧
          (ρ / 6) * (n : ℝ) ≤ ((T2.filter (fun u => u.2.1 = t.2.1)).card : ℝ) ∧
          (ρ / 6) * (n : ℝ) ≤ ((T2.filter (fun u => u.2.2 = t.2.2)).card : ℝ))

/-- Mixed-component Elekes-Szabó surface extraction on smooth non-vertical, three-slot
degree-regularized collinear triples. -/
def H3 : Prop :=
  let ev (p : ℝ²) (P : MvPolynomial (Fin 2) ℝ) := eval (fun i => p i) P
  let g (f : ℝ → ℝ) (x : ℝ) : ℝ² := !₂[x, f x]
  ∀ d : ℕ, ∀ ρ : ℝ, 0 < ρ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ S : Finset ℝ², S.card ≤ n →
    ∀ F G H : MvPolynomial (Fin 2) ℝ, Irreducible F → Irreducible G → Irreducible H →
      2 ≤ F.totalDegree → 2 ≤ G.totalDegree → 2 ≤ H.totalDegree →
      F.totalDegree ≤ d → G.totalDegree ≤ d → H.totalDegree ≤ d →
      ∀ T2 : Finset (S × S × S), ρ * (n : ℝ) ^ 2 ≤ (T2.card : ℝ) →
        (T2 : Set (S × S × S)).InjOn (fun t => line[ℝ, (t.1 : ℝ²), (t.2.1 : ℝ²)]) →
        (∀ t ∈ T2, ev t.1 F = 0 ∧ ev t.2.1 G = 0 ∧ ev t.2.2 H = 0 ∧
          ev t.1 (pderiv 1 F) ≠ 0 ∧ ev t.2.1 (pderiv 1 G) ≠ 0 ∧ ev t.2.2 (pderiv 1 H) ≠ 0 ∧
          (t.1 : ℝ²) 0 ≠ (t.2.1 : ℝ²) 0 ∧ (t.1 : ℝ²) 0 ≠ (t.2.2 : ℝ²) 0 ∧ (t.2.1 : ℝ²) 0 ≠ (t.2.2 : ℝ²) 0 ∧
          Collinear ℝ ({(t.1 : ℝ²), (t.2.1 : ℝ²), (t.2.2 : ℝ²)} : Set ℝ²) ∧
          (ρ / 3) * n ≤ (T2.filter (·.1 = t.1)).card ∧ (ρ / 3) * n ≤ (T2.filter (·.2.1 = t.2.1)).card ∧
          (ρ / 3) * n ≤ (T2.filter (·.2.2 = t.2.2)).card) →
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

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 h3 d δ hδ
  obtain ⟨N₁, hN₁⟩ := h1 d δ hδ
  obtain ⟨N₃, hN₃⟩ := h3 d (δ / 4) (by linarith)
  refine ⟨max N₁ N₃, ?_⟩
  intro n hn S hSn F G H hFi hGi hHi hF2 hG2 hH2 hFd hGd hHd T hTcard hTinj hTprop
  obtain ⟨T1, hT1T, hT1card, hT1sm⟩ :=
    hN₁ n ((le_max_left _ _).trans hn) S hSn F G H hFi hGi hHi hF2 hG2 hH2 hFd hGd hHd
      T hTcard hTinj hTprop
  obtain ⟨T2, hT2T1, hT2card, hT2deg⟩ := h2 (δ / 2) (by linarith) n S hSn T1 hT1card
  have hT2card' : (δ / 4) * (n : ℝ) ^ 2 ≤ (T2.card : ℝ) := by linarith
  have hT2T : T2 ⊆ T := hT2T1.trans hT1T
  refine hN₃ n ((le_max_right _ _).trans hn) S hSn F G H hFi hGi hHi hF2 hG2 hH2 hFd hGd hHd
    T2 hT2card' (hTinj.mono (Finset.coe_subset.mpr hT2T)) ?_
  intro t ht
  obtain ⟨hF0, hG0, hH0, h01, h02, h12, hcol⟩ := hTprop t (hT2T ht)
  obtain ⟨hFs, hGs, hHs⟩ := hT1sm t (hT2T1 ht)
  obtain ⟨hd1, hd2, hd3⟩ := hT2deg t ht
  exact ⟨hF0, hG0, hH0, hFs, hGs, hHs, h01, h02, h12, hcol,
    by linarith, by linarith, by linarith⟩

end OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R2
