import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R1

/-!
# Strictly bipartite submatching extraction for non-vertical interpolation

We reduce `OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R1.H2` by proving secant non-degeneracy
(`v.1 ≠ v.2`, `v.1, v.2 ∉ line[ℝ, p, q]`) and extracting a strictly bipartite submatching `W' ⊆ W`
via 2-coloring averaging.
-/

namespace OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R1_H2_R3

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

/-- Any fixed-point-free matching of size at least `4 * m` contains a strictly bipartite
submatching `W'` of size `m` with disjoint left and right endpoint sets. -/
def H2 : Prop :=
  ∀ m : ℕ, ∀ W : Finset (ℝ² × ℝ²), 4 * m ≤ W.card →
    (∀ v ∈ W, v.1 ≠ v.2) →
    ∃ W' ⊆ W, W'.card = m ∧ Disjoint (W'.image Prod.fst) (W'.image Prod.snd)

/-- Bounded-sample interpolation for a strictly bipartite non-vertical matching with endpoints
off `line[ℝ, p, q]`. -/
def H3 : Prop :=
  ∀ d : ℕ, ∃ m : ℕ, 0 < m ∧ ∃ e : ℕ,
    ∀ S V : Finset ℝ², V ⊆ S → V.Nonempty → NonCollinearFor 5 (S : Set ℝ²) →
    V.card ≤ Module.finrank ℝ (↥(restrictTotalDegree (Fin 2) ℝ e) →ₗ[ℝ] ℝ) →
    ∀ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 → F.totalDegree ≤ d →
    ∀ W' : Finset (ℝ² × ℝ²), W' ⊆ S ×ˢ S → W'.card = m →
    Disjoint (W'.image Prod.fst) (W'.image Prod.snd) →
    (∀ v ∈ W', (v.1 0 : ℝ) ≠ v.2 0) →
    Set.InjOn Prod.fst (W' : Set (ℝ² × ℝ²)) →
    Set.InjOn Prod.snd (W' : Set (ℝ² × ℝ²)) →
    (∀ p ∈ V, eval (fun i => p i) F ≠ 0 ∧
      ∃ q ∈ S, eval (fun i => q i) F ≠ 0 ∧ p ≠ q ∧ ∀ v ∈ W',
        v.1 ∉ line[ℝ, p, q] ∧ v.2 ∉ line[ℝ, p, q] ∧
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
  refine ⟨4 * m, by omega, e, ?_⟩
  intro S V hVS hnc hVcard F hF hdeg W hWS hmW hnv hfst hsnd hpat
  by_cases hVne : V.Nonempty
  · have hWne : ∀ v ∈ W, v.1 ≠ v.2 := fun v hv h => hnv v hv (by rw [h])
    obtain ⟨W', hW'W, hW'card, hdisj⟩ := h2 m W hmW hWne
    exact hinterp S V hVS hVne hnc hVcard F hF hdeg W' (hW'W.trans hWS) hW'card hdisj
      (fun v hv => hnv v (hW'W hv))
      (hfst.mono (Finset.coe_subset.mpr hW'W)) (hsnd.mono (Finset.coe_subset.mpr hW'W))
      (fun p hp => by
        obtain ⟨hpF, q, hqS, hqF, hpq, hqv⟩ := hpat p hp
        refine ⟨hpF, q, hqS, hqF, hpq, fun v hv => ?_⟩
        obtain ⟨hv1F, hv2F, w, hwS, hwF, hwv1, hwv2, hwnot, hwp, hwq, hL1, hL2⟩ := hqv v (hW'W hv)
        obtain ⟨_, hv1not, hv2not⟩ := h1 F p q v.1 v.2 w hpF hqF hpq hv1F hv2F hwF hwv1 hwv2 hwnot hwp hwq
        exact ⟨hv1not, hv2not, hv1F, hv2F, w, hwS, hwF, hwv1, hwv2, hwnot, hwp, hwq, hL1, hL2⟩)
  · rw [Finset.not_nonempty_iff_eq_empty] at hVne
    subst hVne
    exact ⟨1, one_ne_zero, by simp, by simp⟩

end OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R1_H2_R3
