import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R1

/-!
# Secant non-degeneracy and irreducible divisor cover for vertical-slope interpolation

We reduce `OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R1.H1` by isolating:
1. `H1`: secant realization forces `v.1 ≠ v.2` and `v.1, v.2 ∉ line[ℝ, p, q]`.
2. `H2`: any nonzero polynomial `F` of degree `≤ d` admits an irreducible divisor cover `C`
   of cardinality `≤ d`.
3. `H3`: bounded-sample interpolation under non-degenerate vertical matching pairs and the
   irreducible divisor cover `C`.
-/

namespace OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R1_H1_R2

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- Any secant pair realized by distinct external centers `p ≠ q` has distinct endpoints
`v1 ≠ v2`, neither lying on `line[ℝ, p, q]`. -/
def H1 : Prop :=
  ∀ F : MvPolynomial (Fin 2) ℝ, ∀ p q v1 v2 w : ℝ²,
    eval (fun i => p i) F ≠ 0 → eval (fun i => q i) F ≠ 0 → p ≠ q →
    eval (fun i => v1 i) F = 0 → eval (fun i => v2 i) F = 0 → eval (fun i => w i) F = 0 →
    w ≠ v1 → w ≠ v2 → w ∉ line[ℝ, p, q] →
    w ∈ line[ℝ, p, v1] → w ∈ line[ℝ, q, v2] →
    v1 ≠ v2 ∧ v1 ∉ line[ℝ, p, q] ∧ v2 ∉ line[ℝ, p, q]

/-- Every nonzero bivariate real polynomial of degree at most `d` has a finite set `C` of at most
`d` irreducible divisors covering its zero locus. -/
def H2 : Prop :=
  ∀ d : ℕ, ∀ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 → F.totalDegree ≤ d →
    ∃ C : Finset (MvPolynomial (Fin 2) ℝ), C.card ≤ d ∧
      (∀ g ∈ C, Irreducible g ∧ g.totalDegree ≤ d ∧ g ∣ F) ∧
      ∀ p : ℝ², eval (fun i => p i) F = 0 → ∃ g ∈ C, eval (fun i => p i) g = 0

/-- Bounded-sample interpolation for non-degenerate vertical matching pairs with an irreducible
divisor cover `C` of `F`. -/
def H3 : Prop :=
  ∀ d : ℕ, ∃ m : ℕ, 0 < m ∧ ∃ e : ℕ,
    ∀ S V : Finset ℝ², V ⊆ S → V.Nonempty → NonCollinearFor 5 (S : Set ℝ²) →
    V.card ≤ Module.finrank ℝ (↥(restrictTotalDegree (Fin 2) ℝ e) →ₗ[ℝ] ℝ) →
    ∀ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 → F.totalDegree ≤ d →
    ∀ C : Finset (MvPolynomial (Fin 2) ℝ), C.card ≤ d →
      (∀ g ∈ C, Irreducible g ∧ g.totalDegree ≤ d ∧ g ∣ F) →
      (∀ p : ℝ², eval (fun i => p i) F = 0 → ∃ g ∈ C, eval (fun i => p i) g = 0) →
    ∀ W : Finset (ℝ² × ℝ²), W ⊆ S ×ˢ S → m ≤ W.card →
    (∀ v ∈ W, (v.1 0 : ℝ) = v.2 0 ∧ v.1 ≠ v.2) →
    Set.InjOn Prod.fst (W : Set (ℝ² × ℝ²)) →
    Set.InjOn Prod.snd (W : Set (ℝ² × ℝ²)) →
    (∀ p ∈ V, eval (fun i => p i) F ≠ 0 ∧
      ∃ q ∈ S, eval (fun i => q i) F ≠ 0 ∧ p ≠ q ∧ ∀ v ∈ W,
        v.1 ∉ line[ℝ, p, q] ∧ v.2 ∉ line[ℝ, p, q] ∧
        eval (fun i => v.1 i) F = 0 ∧ eval (fun i => v.2 i) F = 0 ∧
        ∃ w ∈ S, eval (fun i => w i) F = 0 ∧ w ≠ v.1 ∧ w ≠ v.2 ∧
          w ∉ line[ℝ, p, q] ∧ w ∈ line[ℝ, p, v.1] ∧ w ∈ line[ℝ, q, v.2] ∧
          line[ℝ, p, v.1] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          line[ℝ, q, v.2] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    ∃ G : MvPolynomial (Fin 2) ℝ, G ≠ 0 ∧ G.totalDegree ≤ e ∧
      ∀ p ∈ V, eval (fun i => p i) G = 0

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 h3 d
  obtain ⟨m, hm, e, hinterp⟩ := h3 d
  refine ⟨m, hm, e, ?_⟩
  intro S V hVS hnc hVcard F hF hdeg W hWS hmW hvert hfst hsnd hpat
  by_cases hVne : V.Nonempty
  · obtain ⟨C, hCcard, hCprop, hCcov⟩ := h2 d F hF hdeg
    obtain ⟨p0, hp0⟩ := hVne
    obtain ⟨hp0F, q0, _, hq0F, hpq0, hpat0⟩ := hpat p0 hp0
    have hWvert : ∀ v ∈ W, (v.1 0 : ℝ) = v.2 0 ∧ v.1 ≠ v.2 := by
      intro v hv
      obtain ⟨hv1F, hv2F, w, _, hwF, hwv1, hwv2, hwnot, hwp, hwq, _, _⟩ := hpat0 v hv
      exact ⟨hvert v hv, (h1 F p0 q0 v.1 v.2 w hp0F hq0F hpq0 hv1F hv2F hwF hwv1 hwv2 hwnot hwp hwq).1⟩
    exact hinterp S V hVS ⟨p0, hp0⟩ hnc hVcard F hF hdeg C hCcard hCprop hCcov W hWS hmW hWvert hfst hsnd
      (fun p hp => by
        obtain ⟨hpF, q, hqS, hqF, hpq, hqv⟩ := hpat p hp
        refine ⟨hpF, q, hqS, hqF, hpq, fun v hv => ?_⟩
        obtain ⟨hv1F, hv2F, w, hwS, hwF, hwv1, hwv2, hwnot, hwp, hwq, hL1, hL2⟩ := hqv v hv
        obtain ⟨_, hv1not, hv2not⟩ := h1 F p q v.1 v.2 w hpF hqF hpq hv1F hv2F hwF hwv1 hwv2 hwnot hwp hwq
        exact ⟨hv1not, hv2not, hv1F, hv2F, w, hwS, hwF, hwv1, hwv2, hwnot, hwp, hwq, hL1, hL2⟩)
  · rw [Finset.not_nonempty_iff_eq_empty] at hVne
    subst hVne
    exact ⟨1, one_ne_zero, by simp, by simp⟩

end OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R1_H1_R2
