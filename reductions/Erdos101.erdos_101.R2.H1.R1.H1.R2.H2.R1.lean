import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R2

/-!
# Non-vertical triple extraction for scalar homogeneous weighting

We reduce `OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R2.H2` by eliminating vertical triples:

1. `H1` (vertical-triple elimination): since distinct vertical lines are pairwise disjoint on `S`
   and each triple `e ∈ T` supplies three distinct collinear points of `S` (lying in pairwise
   disjoint sets `S1, S2, S3`), at most `|S| / 3` triples lie on vertical lines, leaving a dense
   subfamily `T' ⊆ T` of size `≥ (ρ / 2) |S|^2` with `(e.1 : ℝ²) 0 ≠ (e.2.1 : ℝ²) 0`.
2. `H2` (scalar homogeneous weighting for non-vertical tripartite triples): extract `U ⊆ T'`
   and nonzero point weights `h, s` satisfying the two scalar projective-division equations.
-/

namespace OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R1

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles
open scoped Classical

/-- Vertical-triple elimination for a tripartite line-injective collinear-triple family. -/
def H1 : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ N : ℕ, ∀ S : Finset ℝ²,
    N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ S1 S2 S3 : Finset ℝ²,
      S1 ⊆ S ∧ S2 ⊆ S ∧ S3 ⊆ S ∧
      Disjoint S1 S2 ∧ Disjoint S1 S3 ∧ Disjoint S2 S3 →
    ∀ T : Finset (S × S × S), ρ * (S.card : ℝ) ^ 2 ≤ T.card →
      (T : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
      (∀ e ∈ T, (e.1 : ℝ²) ∈ S1 ∧ (e.2.1 : ℝ²) ∈ S2 ∧ (e.2.2 : ℝ²) ∈ S3 ∧
        line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
      ∃ T' ⊆ T, (ρ / 2) * (S.card : ℝ) ^ 2 ≤ T'.card ∧
        ∀ e ∈ T', (e.1 : ℝ²) 0 ≠ (e.2.1 : ℝ²) 0

/-- Scalar homogeneous weighting on a dense non-vertical tripartite collinear-triple family. -/
def H2 : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ S : Finset ℝ²,
    N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ S1 S2 S3 : Finset ℝ²,
      S1 ⊆ S ∧ S2 ⊆ S ∧ S3 ⊆ S ∧
      Disjoint S1 S2 ∧ Disjoint S1 S3 ∧ Disjoint S2 S3 →
    ∀ T' : Finset (S × S × S), ρ * (S.card : ℝ) ^ 2 ≤ T'.card →
      (T' : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
      (∀ e ∈ T', (e.1 : ℝ²) ∈ S1 ∧ (e.2.1 : ℝ²) ∈ S2 ∧ (e.2.2 : ℝ²) ∈ S3 ∧
        line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∧
        (e.1 : ℝ²) 0 ≠ (e.2.1 : ℝ²) 0) →
    ∃ U ⊆ T', η * (S.card : ℝ) ^ 2 ≤ U.card ∧
      ∃ h s : ℝ² → ℝˣ, (∀ x ∈ S, s x ≠ 1) ∧
        ∀ e ∈ U, ∀ t : ℝ,
          (e.2.2 : ℝ²) = (1 - t) • (e.1 : ℝ²) + t • (e.2.1 : ℝ²) →
          (h e.2.2 : ℝ) = (1 - (s e.1 : ℝ)) * (h e.1 : ℝ) + (s e.1 : ℝ) * (h e.2.1 : ℝ) ∧
          t * (h e.2.2 : ℝ) = (s e.1 : ℝ) * (h e.2.1 : ℝ)

/-- Reducing scalar homogeneous weighting to non-vertical tripartite triple families. -/
theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R2.H2 := by
  intro h1 h2 ρ hρ
  obtain ⟨N₁, hN₁⟩ := h1 ρ hρ
  obtain ⟨η, hη, N₂, hN₂⟩ := h2 (ρ / 2) (by linarith)
  refine ⟨η, hη, max N₁ N₂, ?_⟩
  intro S hN hcap S1 S2 S3 hS T hTcard hTinj hTmem
  obtain ⟨T', hT'sub, hT'card, hnonv⟩ :=
    hN₁ S ((le_max_left N₁ N₂).trans hN) hcap S1 S2 S3 hS T hTcard hTinj hTmem
  obtain ⟨U, hUsub, hUcard, h, s, hs1, hUeq⟩ :=
    hN₂ S ((le_max_right N₁ N₂).trans hN) hcap S1 S2 S3 hS T' hT'card
      (hTinj.mono (Finset.coe_subset.mpr hT'sub))
      (fun e he => let ⟨a1, a2, a3, a4, a5⟩ := hTmem e (hT'sub he)
        ⟨a1, a2, a3, a4, a5, hnonv e he⟩)
  exact ⟨U, hUsub.trans hT'sub, hUcard, h, s, hs1, hUeq⟩

end OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R1
