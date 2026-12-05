import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H2_R1

/-!
# Horizontal-slope matching split and irreducible curve factorization

We reduce `OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1.H2` by splitting the fixed matching by
horizontal versus non-horizontal endpoint slopes and decomposing `F` into irreducible divisors:
1. `H1`: any matching of size `m₁ + m₂` contains either a horizontal submatching of size `m₁`
   or a non-horizontal submatching of size `m₂`.
2. `H2`: any nonzero polynomial `F` of degree `≤ d` has a set `C` of at most `d` irreducible
   divisors covering all real zeros of `F`.
3. `H3`: curve capture from a slope-pure (horizontal or non-horizontal) fixed matching together
   with an irreducible divisor cover `C` of `F`.
-/

namespace OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R2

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

/-- Curve capture from a fixed horizontal or non-horizontal matching together with an irreducible
divisor cover of `F`. -/
def H3 : Prop :=
  ∀ d : ℕ, ∃ m : ℕ, 25 ≤ m ∧ ∀ C₀ : ℕ, 0 < C₀ → ∃ e : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ S T U : Finset ℝ², N ≤ S.card → T ⊆ S → U ⊆ T → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 → F.totalDegree ≤ d →
    ∀ C : Finset (MvPolynomial (Fin 2) ℝ), C.card ≤ d →
      (∀ g ∈ C, Irreducible g ∧ g.totalDegree ≤ d ∧ g ∣ F) →
      (∀ p : ℝ², eval (fun i => p i) F = 0 → ∃ g ∈ C, eval (fun i => p i) g = 0) →
      (∀ p ∈ T, eval (fun i => p i) F ≠ 0) → S.card ≤ C₀ * U.card →
      ∀ W' : Finset (ℝ² × ℝ²), W' ⊆ S ×ˢ S → W'.card = m →
        ((∀ v ∈ W', (v.1 1 : ℝ) = v.2 1) ∨ (∀ v ∈ W', (v.1 1 : ℝ) ≠ v.2 1)) →
        Set.InjOn Prod.fst (W' : Set (ℝ² × ℝ²)) →
        Set.InjOn Prod.snd (W' : Set (ℝ² × ℝ²)) →
        (∀ p ∈ U, ∃ q ∈ T, p ≠ q ∧ ∀ v ∈ W',
          eval (fun i => v.1 i) F = 0 ∧ eval (fun i => v.2 i) F = 0 ∧
          ∃ w ∈ S, eval (fun i => w i) F = 0 ∧ w ≠ v.1 ∧ w ≠ v.2 ∧
            w ∉ line[ℝ, p, q] ∧ w ∈ line[ℝ, p, v.1] ∧ w ∈ line[ℝ, q, v.2] ∧
            line[ℝ, p, v.1] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
            line[ℝ, q, v.2] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      ∃ G : MvPolynomial (Fin 2) ℝ, G ≠ 0 ∧ G.totalDegree ≤ e ∧
        c * S.card ≤ (T.filter (fun p => eval (fun i => p i) G = 0)).card

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 h3 d
  obtain ⟨m, hm, hcap⟩ := h3 d
  refine ⟨m + m, by omega, fun C₀ hC₀ => ?_⟩
  obtain ⟨e, c, hc, N, hloc⟩ := hcap C₀ hC₀
  refine ⟨e, c, hc, N, ?_⟩
  intro S T U hN hTS hUT hnc F hF hdeg hout hmany W hW
  obtain ⟨hWS, hWcard, hfst, hsnd, hpat⟩ := hW
  obtain ⟨C, hCcard, hCprop, hCcov⟩ := h2 d F hF hdeg
  have hsplit := h1 m m W (by omega)
  have hrun : ∀ W' ⊆ W, W'.card = m →
      ((∀ v ∈ W', (v.1 1 : ℝ) = v.2 1) ∨ (∀ v ∈ W', (v.1 1 : ℝ) ≠ v.2 1)) →
      ∃ G : MvPolynomial (Fin 2) ℝ, G ≠ 0 ∧ G.totalDegree ≤ e ∧
        c * S.card ≤ (T.filter (fun p => eval (fun i => p i) G = 0)).card := by
    intro W' hW'W hW'card hpure
    exact hloc S T U hN hTS hUT hnc F hF hdeg C hCcard hCprop hCcov hout hmany W'
      (hW'W.trans hWS) hW'card hpure
      (hfst.mono (Finset.coe_subset.mpr hW'W)) (hsnd.mono (Finset.coe_subset.mpr hW'W))
      (fun p hp => by
        obtain ⟨q, hq, hpq, hqv⟩ := hpat p hp
        exact ⟨q, hq, hpq, fun v hv => hqv v (hW'W hv)⟩)
  rcases hsplit with ⟨W', hW'W, hW'card, hhor⟩ | ⟨W', hW'W, hW'card, hnh⟩
  · exact hrun W' hW'W hW'card (Or.inl hhor)
  · exact hrun W' hW'W hW'card (Or.inr hnh)

end OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R2
