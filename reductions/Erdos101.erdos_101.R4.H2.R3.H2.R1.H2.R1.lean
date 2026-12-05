import OMAReductions.R_Erdos101_erdos_101_R4_H2_R3_H2_R1

/-! Triangle removal for four-point secants crossing three vertical cuts. -/

namespace OMA.R_Erdos101_erdos_101_R4_H2_R3_H2_R1_H2_R1

open EuclideanGeometry
open scoped Classical Finset

/-- Encode each outer pair by its line and choose its first, second and fourth
points. Each pair of chosen coordinates determines the line. -/
def H1 : Prop :=
  ∀ (V : Finset ℝ²), NonCollinearFor 5 (V : Set ℝ²) →
    ∀ s t u : ℝ, s < t → t < u →
    ∃ (A : Finset (AffineSubspace ℝ ℝ²)) (x y z : AffineSubspace ℝ ℝ² → ℝ²),
      ((V ×ˢ V).filter (fun e => e.1 0 < s ∧ u < e.2 0 ∧
        (∃ b ∈ V, s < b 0 ∧ b 0 < t ∧ b ∈ line[ℝ, e.1, e.2]) ∧
        (∃ c ∈ V, t < c 0 ∧ c 0 < u ∧ c ∈ line[ℝ, e.1, e.2]))).card ≤ A.card ∧
      (∀ L ∈ A, x L ∈ V ∧ y L ∈ V ∧ z L ∈ V ∧
        x L 0 < s ∧ s < y L 0 ∧ y L 0 < t ∧ u < z L 0 ∧
        L = line[ℝ, x L, z L] ∧ y L ∈ L ∧
        ∃ c ∈ V, t < c 0 ∧ c 0 < u ∧ c ∈ L) ∧
      Set.InjOn (fun L => (x L, y L)) (A : Set _) ∧
      Set.InjOn (fun L => (y L, z L)) (A : Set _) ∧
      Set.InjOn (fun L => (z L, x L)) (A : Set _)

/-- Tripartite triangle removal in indexed form. A quadratic packing of
edge-disjoint triangles forces cubically many triangles assembled from three
different members of the packing. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ,
    ∀ (α ι : Type) (V : Finset α) (A : Finset ι) (x y z : ι → α),
    N ≤ V.card → δ * (V.card : ℝ) ^ 2 ≤ A.card →
    (∀ i ∈ A, x i ∈ V ∧ y i ∈ V ∧ z i ∈ V) →
    Set.InjOn (fun i => (x i, y i)) (A : Set _) →
    Set.InjOn (fun i => (y i, z i)) (A : Set _) →
    Set.InjOn (fun i => (z i, x i)) (A : Set _) →
    ε * (V.card : ℝ) ^ 3 ≤ (((A ×ˢ (A ×ˢ A)).filter (fun p =>
      p.1 ≠ p.2.1 ∧ p.2.1 ≠ p.2.2 ∧ p.2.2 ≠ p.1 ∧
      x p.1 = x p.2.1 ∧ y p.2.1 = y p.2.2 ∧ z p.2.2 = z p.1)).card : ℝ)

/-- Three distinct four-strip secants rarely form a triangle with corners
of V in the first, second and fourth strips respectively. -/
def H3 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ (V : Finset ℝ²),
    N ≤ V.card → NonCollinearFor 5 (V : Set ℝ²) →
    ∀ (s t u : ℝ), s < t → t < u → ∀ A : Finset (AffineSubspace ℝ ℝ²),
    (∀ L ∈ A, ∃ a ∈ V, ∃ b ∈ V, ∃ c ∈ V, ∃ d ∈ V,
      a 0 < s ∧ s < b 0 ∧ b 0 < t ∧ t < c 0 ∧ c 0 < u ∧ u < d 0 ∧
      L = line[ℝ, a, d] ∧ b ∈ L ∧ c ∈ L) →
    (((A ×ˢ (A ×ˢ A)).filter (fun p =>
      p.1 ≠ p.2.1 ∧ p.2.1 ≠ p.2.2 ∧ p.2.2 ≠ p.1 ∧
      (∃ a ∈ V, a 0 < s ∧ a ∈ p.1 ∧ a ∈ p.2.1) ∧
      (∃ b ∈ V, s < b 0 ∧ b 0 < t ∧ b ∈ p.2.1 ∧ b ∈ p.2.2) ∧
      (∃ d ∈ V, u < d 0 ∧ d ∈ p.2.2 ∧ d ∈ p.1))).card : ℝ) < ε * (V.card : ℝ) ^ 3

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R4_H2_R3_H2_R1.H2 := by
  intro encode removal sparse δ hδ
  obtain ⟨ε, hε, M, many⟩ := removal δ hδ
  obtain ⟨N, few⟩ := sparse ε hε
  refine ⟨max M N, ?_⟩
  intro V hn hnc s t u hst htu
  by_contra! hdense
  obtain ⟨A, x, y, z, hcard, hpts, hxy, hyz, hzx⟩ := encode V hnc s t u hst htu
  have lower := many _ _ V A x y z ((le_max_left M N).trans hn)
    (hdense.trans (by exact_mod_cast hcard))
    (fun i hi => ⟨(hpts i hi).1, (hpts i hi).2.1, (hpts i hi).2.2.1⟩) hxy hyz hzx
  have upper := few V ((le_max_right M N).trans hn) hnc s t u hst htu A (by
    intro L hL
    obtain ⟨hx, hy, hz, hs, hsy, hyt, hu, he, hb, c, hc, htc, hcu, hcl⟩ := hpts L hL
    exact ⟨_, hx, _, hy, _, hc, _, hz, hs, hsy, hyt, htc, hcu, hu, he, hb, hcl⟩)
  apply (not_lt_of_ge lower)
  apply lt_of_le_of_lt _ upper
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro p hp
  simp only [Finset.mem_filter] at hp
  obtain ⟨hm, hij, hjk, hki, ex, ey, ez⟩ := hp
  obtain ⟨hi, hjk'⟩ := Finset.mem_product.mp hm
  obtain ⟨hj, hk⟩ := Finset.mem_product.mp hjk'
  have endpoints : ∀ L ∈ A, x L ∈ L ∧ z L ∈ L := by
    intro L hL
    obtain ⟨_, _, _, _, _, _, _, he, _⟩ := hpts L hL
    constructor
    · simpa only [← he] using left_mem_affineSpan_pair ℝ (x L) (z L)
    · simpa only [← he] using right_mem_affineSpan_pair ℝ (x L) (z L)
  obtain ⟨xi, _, _, xsi, _⟩ := hpts _ hi
  obtain ⟨_, yj, _, _, syj, yjt, _, _, yLj, _⟩ := hpts _ hj
  obtain ⟨_, _, zk, _, _, _, uzk, _, yLk, _⟩ := hpts _ hk
  exact Finset.mem_filter.mpr ⟨hm, hij, hjk, hki,
    ⟨_, xi, xsi, (endpoints _ hi).1, ex.symm ▸ (endpoints _ hj).1⟩,
    ⟨_, yj, syj, yjt, yLj, ey.symm ▸ yLk⟩,
    ⟨_, zk, uzk, (endpoints _ hk).2, ez.symm ▸ (endpoints _ hi).2⟩⟩

end OMA.R_Erdos101_erdos_101_R4_H2_R3_H2_R1_H2_R1
