import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H2_R1

/-!
# Secant non-degeneracy and strictly bipartite submatching extraction

We reduce `OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1.H2` by showing that every realized matching
is fixed-point-free with endpoints off `line[ℝ, p, q]` and extracting a strictly bipartite
submatching via 2-coloring averaging:
1. `H1`: secant realization forces `v.1 ≠ v.2`, `v.1 ∉ line[ℝ, p, q]`, and `v.2 ∉ line[ℝ, p, q]`.
2. `H2`: any fixed-point-free matching of size `4 * m` contains a submatching `W'` of size `m`
   with `Disjoint (W'.image Prod.fst) (W'.image Prod.snd)`.
3. `H3`: curve capture from a strictly bipartite matching with endpoints off `line[ℝ, p, q]`.
-/

namespace OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R3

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

/-- Curve capture from a fixed strictly bipartite matching whose endpoints stay off `line[ℝ, p, q]`. -/
def H3 : Prop :=
  ∀ d : ℕ, ∃ m : ℕ, 25 ≤ m ∧ ∀ C₀ : ℕ, 0 < C₀ → ∃ e : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ S T U : Finset ℝ², N ≤ S.card → T ⊆ S → U ⊆ T → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 → F.totalDegree ≤ d →
      (∀ p ∈ T, eval (fun i => p i) F ≠ 0) → S.card ≤ C₀ * U.card →
      ∀ W' : Finset (ℝ² × ℝ²), W' ⊆ S ×ˢ S → W'.card = m →
        Disjoint (W'.image Prod.fst) (W'.image Prod.snd) →
        Set.InjOn Prod.fst (W' : Set (ℝ² × ℝ²)) →
        Set.InjOn Prod.snd (W' : Set (ℝ² × ℝ²)) →
        (∀ p ∈ U, ∃ q ∈ T, p ≠ q ∧ ∀ v ∈ W',
          v.1 ∉ line[ℝ, p, q] ∧ v.2 ∉ line[ℝ, p, q] ∧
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
  refine ⟨4 * m, by omega, fun C₀ hC₀ => ?_⟩
  obtain ⟨e, c, hc, N, hloc⟩ := hcap C₀ hC₀
  refine ⟨e, c, hc, max N 1, ?_⟩
  intro S T U hN hTS hUT hnc F hF hdeg hout hmany W hW
  obtain ⟨hWS, hWcard, hfst, hsnd, hpat⟩ := hW
  have hS1 : 1 ≤ S.card := le_trans (le_max_right _ _) hN
  have hUpos : 0 < U.card := by nlinarith
  obtain ⟨p0, hp0⟩ := Finset.card_pos.mp hUpos
  obtain ⟨q0, hq0, hpq0, hpat0⟩ := hpat p0 hp0
  have hWne : ∀ v ∈ W, v.1 ≠ v.2 := by
    intro v hv
    obtain ⟨hv1F, hv2F, w, _, hwF, hwv1, hwv2, hwnot, hwp, hwq, _, _⟩ := hpat0 v hv
    exact (h1 F p0 q0 v.1 v.2 w (hout p0 (hUT hp0)) (hout q0 hq0) hpq0
      hv1F hv2F hwF hwv1 hwv2 hwnot hwp hwq).1
  obtain ⟨W', hW'W, hW'card, hdisj⟩ := h2 m W (by omega) hWne
  exact hloc S T U (le_trans (le_max_left _ _) hN) hTS hUT hnc F hF hdeg hout hmany W'
    (hW'W.trans hWS) hW'card hdisj
    (hfst.mono (Finset.coe_subset.mpr hW'W)) (hsnd.mono (Finset.coe_subset.mpr hW'W))
    (fun p hp => by
      obtain ⟨q, hq, hpq, hqv⟩ := hpat p hp
      refine ⟨q, hq, hpq, fun v hv => ?_⟩
      obtain ⟨hv1F, hv2F, w, hwS, hwF, hwv1, hwv2, hwnot, hwp, hwq, hL1, hL2⟩ := hqv v (hW'W hv)
      obtain ⟨_, hv1not, hv2not⟩ := h1 F p q v.1 v.2 w (hout p (hUT hp)) (hout q hq) hpq
        hv1F hv2F hwF hwv1 hwv2 hwnot hwp hwq
      exact ⟨hv1not, hv2not, hv1F, hv2F, w, hwS, hwF, hwv1, hwv2, hwnot, hwp, hwq, hL1, hL2⟩)

end OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R3
