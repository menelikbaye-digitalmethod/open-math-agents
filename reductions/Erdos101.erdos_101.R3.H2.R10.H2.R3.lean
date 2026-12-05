import OMAReductions.R_Erdos101_erdos_101_R3_H2_R10

/-! Reduce the four-point-line estimate to an incidence bound for four
pairwise disjoint anchor sets by coloring the anchors of the core. -/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R10_H2_R3

open EuclideanGeometry
open scoped Classical Finset

/- Choose four supporting anchors for each point. An anchor can occur only on
secants through another anchor, each carrying at most two eligible points. -/
def H1 : Prop :=
  ∀ B U : Finset ℝ²,
    (∀ a ∈ B, ∀ b ∈ B, a ≠ b → (U.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 2) →
    (∀ p ∈ U, ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
      p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]) →
    ∃ S : ℝ² → Finset ℝ²,
      (∀ p ∈ U, S p ⊆ B ∧ (S p).card ≤ 4 ∧
        ∃ a ∈ S p, ∃ b ∈ S p, ∃ c ∈ S p, ∃ d ∈ S p,
          a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
          p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]) ∧
      ∀ a, (U.filter (fun p => a ∈ S p)).card ≤ 2 * B.card

/- In a linear four-uniform hypergraph, intersecting supports spoil at most
4 D |U| edges by counting ordered pairs of points with a shared label.
On any remaining edge random four-coloring of the labels makes the four
supports monochromatic in prescribed distinct colors with probability
at least 4^(-16). -/
def H2 : Prop :=
  ∀ (T U : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²))
    (S : ℝ² → Finset ℝ²) (D : ℕ),
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
      (U.filter (fun p => p ∈ L)).card = 4) →
    (∀ p ∈ U, (S p).card ≤ 4) →
    (∀ a, (U.filter (fun p => a ∈ S p)).card ≤ D) →
    ∃ (f : ℝ² → Fin 4) (F : Finset (AffineSubspace ℝ ℝ²)), F ⊆ A ∧
      A.card ≤ 4 * D * U.card + 4 ^ 16 * F.card ∧
      ∀ L ∈ F, ∀ i, ∃ p ∈ U, p ∈ L ∧ ∀ a ∈ S p, f a = i

/- Transversal incidence estimate for four disjoint anchor sets. Each line
must hit a double-secant intersection generated internally by each set. -/
def H3 : Prop :=
  ∀ k C : ℕ, 0 < k → ∃ N : ℕ, ∀ (T : Finset ℝ²) (W : Fin 4 → Finset ℝ²)
    (F : Finset (AffineSubspace ℝ ℝ²)), N ≤ T.card → NonCollinearFor 5 (T : Set ℝ²) →
    (∀ i, W i ⊆ T ∧ (W i).card ^ 2 ≤ C * T.card) →
    (∀ i j, i ≠ j → Disjoint (W i) (W j)) →
    (∀ L ∈ F, L ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
      ∃ q : Fin 4 → ℝ², Function.Injective q ∧ ∀ i, q i ∈ T ∧ q i ∈ L ∧
        (∀ j, q i ∉ W j) ∧
        ∃ a ∈ W i, ∃ b ∈ W i, ∃ c ∈ W i, ∃ d ∈ W i,
          a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
          q i ∈ line[ℝ, a, b] ∧ q i ∈ line[ℝ, c, d]) →
    k * F.card < T.card ^ 2

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R3_H2_R10.H2 := by
  intro h1 h2 h3 s C hs
  obtain ⟨N, hN⟩ := h3 (8 * s * 4 ^ 16) C (by positivity)
  refine ⟨max N ((64 * s) ^ 2 * C + 1), ?_⟩
  intro T B U hlarge hnc hBT hU _ hsize hcap hgen A hA _
  have hUT : U ⊆ T := hU.trans Finset.sdiff_subset
  obtain ⟨S, hS, hload⟩ := h1 B U (fun a ha b hb hab =>
    (Finset.card_le_card (Finset.filter_subset_filter _ hU)).trans (hcap a ha b hb hab)) hgen
  obtain ⟨f, F, hFA, hcount, hcolor⟩ := h2 T U A S _ hA
    (fun p hp => (hS p hp).2.1) hload
  let W := fun i : Fin 4 => B.filter (fun a => f a = i)
  have hW (i) : W i ⊆ B := Finset.filter_subset _ _
  have hsmall := hN T W F ((le_max_left ..).trans hlarge) hnc
    (fun i => ⟨(hW i).trans hBT, (Nat.pow_le_pow_left (Finset.card_le_card (hW i)) 2).trans hsize⟩)
    (fun i j hij => Finset.disjoint_left.mpr (fun _ hi hj =>
      hij ((Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2))) (by
      intro L hL
      refine ⟨(hA L (hFA hL)).1, ?_⟩
      choose q hq hqL hqf using hcolor L hL
      refine ⟨q, ?_, ?_⟩
      · intro i j heq
        obtain ⟨_, _, a, ha, _⟩ := hS (q i) (hq i)
        exact (hqf i a ha).symm.trans (hqf j a (heq ▸ ha))
      intro i
      let p := q i
      have hp : p ∈ U := hq i
      obtain ⟨hSB, _, a, ha, b, hb, c, hc, d, hd, hrest⟩ := hS p hp
      have hSW : S p ⊆ W i := fun x hx => Finset.mem_filter.mpr ⟨hSB hx, hqf i x hx⟩
      exact ⟨hUT hp, hqL i, fun j hw => (Finset.mem_sdiff.mp (hU hp)).2 (hW j hw),
        a, hSW ha, b, hSW hb, c, hSW hc, d, hSW hd, hrest⟩)
  have ht : (64 * s) ^ 2 * C < T.card := by
    have := (le_max_right N ((64 * s) ^ 2 * C + 1)).trans hlarge
    omega
  have hb : 64 * s * B.card ≤ T.card := by
    by_contra! h
    have hlow := Nat.mul_self_le_mul_self (Nat.le_of_lt h)
    have hhigh := Nat.mul_le_mul_left ((64 * s) ^ 2) hsize
    have hstrict := Nat.mul_lt_mul_of_pos_right ht (by omega : 0 < T.card)
    nlinarith only [hlow, hhigh, hstrict]
  have he := Nat.mul_le_mul hb (Finset.card_le_card hUT)
  have htotal := Nat.mul_le_mul_left (8 * s) hcount
  nlinarith only [he, htotal, hsmall]

end OMA.R_Erdos101_erdos_101_R3_H2_R10_H2_R3
