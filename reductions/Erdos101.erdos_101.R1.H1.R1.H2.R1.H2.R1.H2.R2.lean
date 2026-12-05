import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R1

/-!
# Horizontal-slope split and irreducible divisor cover for non-vertical interpolation

We reduce `OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R1.H2` by splitting the non-vertical
matching into purely horizontal versus strictly non-horizontal submatchings and decomposing
`F` into irreducible divisors.
-/

namespace OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R1_H2_R2

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- Any matching of size at least `m₁ + m₂` contains either a horizontal submatching of size
`m₁` or a non-horizontal submatching of size `m₂`. -/
def H1 : Prop :=
  ∀ m₁ m₂ : ℕ, ∀ W : Finset (ℝ² × ℝ²), m₁ + m₂ ≤ W.card →
    (∃ W' ⊆ W, W'.card = m₁ ∧ ∀ v ∈ W', (v.1 1 : ℝ) = v.2 1) ∨
    (∃ W' ⊆ W, W'.card = m₂ ∧ ∀ v ∈ W', (v.1 1 : ℝ) ≠ v.2 1)

/-- Every nonzero bivariate real polynomial of degree at most `d` has a finite set `C` of at most
`d` irreducible divisors covering its zero locus. -/
def H2 : Prop :=
  ∀ d : ℕ, ∀ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 → F.totalDegree ≤ d →
    ∃ C : Finset (MvPolynomial (Fin 2) ℝ), C.card ≤ d ∧
      (∀ g ∈ C, Irreducible g ∧ g.totalDegree ≤ d ∧ g ∣ F) ∧
      ∀ p : ℝ², eval (fun i => p i) F = 0 → ∃ g ∈ C, eval (fun i => p i) g = 0

/-- Bounded-sample interpolation for a slope-pure non-vertical matching with an irreducible
divisor cover `C` of `F`. -/
def H3 : Prop :=
  ∀ d : ℕ, ∃ m : ℕ, 0 < m ∧ ∃ e : ℕ,
    ∀ S V : Finset ℝ², V ⊆ S → NonCollinearFor 5 (S : Set ℝ²) →
    V.card ≤ Module.finrank ℝ (↥(restrictTotalDegree (Fin 2) ℝ e) →ₗ[ℝ] ℝ) →
    ∀ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 → F.totalDegree ≤ d →
    ∀ C : Finset (MvPolynomial (Fin 2) ℝ), C.card ≤ d →
      (∀ g ∈ C, Irreducible g ∧ g.totalDegree ≤ d ∧ g ∣ F) →
      (∀ p : ℝ², eval (fun i => p i) F = 0 → ∃ g ∈ C, eval (fun i => p i) g = 0) →
    ∀ W' : Finset (ℝ² × ℝ²), W' ⊆ S ×ˢ S → W'.card = m →
    (∀ v ∈ W', (v.1 0 : ℝ) ≠ v.2 0) →
    ((∀ v ∈ W', (v.1 1 : ℝ) = v.2 1) ∨ (∀ v ∈ W', (v.1 1 : ℝ) ≠ v.2 1)) →
    Set.InjOn Prod.fst (W' : Set (ℝ² × ℝ²)) →
    Set.InjOn Prod.snd (W' : Set (ℝ² × ℝ²)) →
    (∀ p ∈ V, eval (fun i => p i) F ≠ 0 ∧
      ∃ q ∈ S, eval (fun i => q i) F ≠ 0 ∧ p ≠ q ∧ ∀ v ∈ W',
        eval (fun i => v.1 i) F = 0 ∧ eval (fun i => v.2 i) F = 0 ∧
        ∃ w ∈ S, eval (fun i => w i) F = 0 ∧ w ≠ v.1 ∧ w ≠ v.2 ∧
          w ∉ line[ℝ, p, q] ∧ w ∈ line[ℝ, p, v.1] ∧ w ∈ line[ℝ, q, v.2] ∧
          line[ℝ, p, v.1] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          line[ℝ, q, v.2] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    ∃ G : MvPolynomial (Fin 2) ℝ, G ≠ 0 ∧ G.totalDegree ≤ e ∧
      ∀ p ∈ V, eval (fun i => p i) G = 0

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 d
  obtain ⟨m, hm, e, hinterp⟩ := h3 d
  refine ⟨m + m, by omega, e, ?_⟩
  intro S V hVS hnc hVcard F hF hdeg W hWS hmW hnv hfst hsnd hpat
  obtain ⟨C, hCcard, hCprop, hCcov⟩ := h2 d F hF hdeg
  have hrun : ∀ W' ⊆ W, W'.card = m →
      ((∀ v ∈ W', (v.1 1 : ℝ) = v.2 1) ∨ (∀ v ∈ W', (v.1 1 : ℝ) ≠ v.2 1)) →
      ∃ G : MvPolynomial (Fin 2) ℝ, G ≠ 0 ∧ G.totalDegree ≤ e ∧
        ∀ p ∈ V, eval (fun i => p i) G = 0 := by
    intro W' hW'W hW'card hpure
    exact hinterp S V hVS hnc hVcard F hF hdeg C hCcard hCprop hCcov W'
      (hW'W.trans hWS) hW'card (fun v hv => hnv v (hW'W hv)) hpure
      (hfst.mono (Finset.coe_subset.mpr hW'W)) (hsnd.mono (Finset.coe_subset.mpr hW'W))
      (fun p hp => by
        obtain ⟨hpF, q, hqS, hqF, hpq, hqv⟩ := hpat p hp
        exact ⟨hpF, q, hqS, hqF, hpq, fun v hv => hqv v (hW'W hv)⟩)
  rcases h1 m m W hmW with ⟨W', hW'W, hW'card, hhor⟩ | ⟨W', hW'W, hW'card, hnh⟩
  · exact hrun W' hW'W hW'card (Or.inl hhor)
  · exact hrun W' hW'W hW'card (Or.inr hnh)

end OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R1_H2_R2
