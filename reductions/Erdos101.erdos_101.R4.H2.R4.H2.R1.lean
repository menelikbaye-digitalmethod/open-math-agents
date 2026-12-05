import OMAReductions.R_Erdos101_erdos_101_R4_H2_R4

/-! A dense bucket of rainbow lines forces many four-point transversals
to a single pencil, by applying a matching estimate to three color classes. -/

namespace OMA.R_Erdos101_erdos_101_R4_H2_R4_H2_R1

open EuclideanGeometry
open scoped Classical

/-- In a bipartite graph with edge set I, g and h give the endpoints and f
colors the edges. Each color class is a matching. If the colors in B carry
quadratically many edges, one of their matchings has quadratically many
edges of other colors between its two sets of endpoints.

For the triangle removal argument, use three disjoint copies of S for the
colors and the two endpoint sets. Each edge of a selected color supplies an
edge-disjoint triangle. Removing all triangles costs at least B.card * D
edges, so triangle removal gives cubically many triangles. Discard the
original triangles and average over their color vertices. -/
def H1 : Prop :=
  ∀ c : ℝ, 0 < c → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ,
    ∀ (α ι : Type) [DecidableEq α] (S B : Finset α) (I : Finset ι) (f g h : ι → α) (D : ℕ),
      N ≤ S.card → B ⊆ S →
      (∀ i ∈ I, g i ∈ S ∧ h i ∈ S) →
      Set.InjOn (fun i => (f i, g i)) (I : Set ι) →
      Set.InjOn (fun i => (f i, h i)) (I : Set ι) →
      Set.InjOn (fun i => (g i, h i)) (I : Set ι) →
      c * (S.card : ℝ) ^ 2 ≤ (B.card : ℝ) * D →
      (∀ p ∈ B, D ≤ (I.filter (fun i => f i = p)).card) →
      ∃ p ∈ B, δ * (S.card : ℝ) ^ 2 ≤
        (I.filter (fun i => f i ≠ p ∧
          (∃ j ∈ I, f j = p ∧ g j = g i) ∧
          (∃ k ∈ I, f k = p ∧ h k = h i))).card

/-- Fix a point p and mark the other points on the four-point lines through
p. Bound the four-point lines off p containing at least two marked points.
Only this single pencil enters the geometric estimate. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ (V : Finset ℝ²) (p : ℝ²)
    (A : Finset (AffineSubspace ℝ ℝ²)), N ≤ V.card →
    NonCollinearFor 5 (V : Set ℝ²) → p ∈ V →
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 (V : Set ℝ²)) →
    ((A.filter (fun L => p ∉ L ∧ 2 ≤ (V.filter (fun q =>
      q ∈ L ∧ line[ℝ, p, q] ∈ linesWithPointsFor 4 (V : Set ℝ²))).card)).card : ℝ)
      < δ * (V.card : ℝ) ^ 2

lemma pair_injective {V X Y : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    {f g : AffineSubspace ℝ ℝ² → ℝ²} (hd : Disjoint X Y)
    (hr : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (V : Set ℝ²))
    (hf : ∀ L ∈ A, f L ∈ X ∧ f L ∈ L) (hg : ∀ L ∈ A, g L ∈ Y ∧ g L ∈ L) :
    Set.InjOn (fun L => (f L, g L)) (A : Set (AffineSubspace ℝ ℝ²)) := by
  intro L hL M hM he
  obtain ⟨ef, eg⟩ := Prod.mk.inj he
  have hne : f L ≠ g L := fun e => Finset.disjoint_left.mp hd (hf L hL).1 (e ▸ (hg L hL).1)
  have lineL := OMA.R_Erdos101_erdos_101_R4.line_through (hr L hL) (hf L hL).2 (hg L hL).2 hne
  have lineM := OMA.R_Erdos101_erdos_101_R4.line_through (hr M hM)
    (ef ▸ (hf M hM).2 : f L ∈ M) (eg ▸ (hg M hM).2 : g L ∈ M) hne
  exact lineL.symm.trans lineM

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R4_H2_R4.H2 := by
  intro hmatch hpencil η c _ hc
  obtain ⟨δ, hδ, N, many⟩ := hmatch c hc
  obtain ⟨M, few⟩ := hpencil δ hδ
  refine ⟨max N M, ?_⟩
  intro V V0 V1 V2 V3 B A D hsize hfive s0 s1 s2 _ sB d01 d02 _ d12 _ _
    _ _ _ _ hr _ _ _ _ _ _ _ _ hmass hdeg
  let hit (X : Finset ℝ²) (L : AffineSubspace ℝ ℝ²) :=
    Classical.epsilon (fun q : ℝ² => q ∈ X ∧ q ∈ L)
  have spec {X : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
      (h : (X.filter (fun q => q ∈ L)).card = 1) : hit X L ∈ X ∧ hit X L ∈ L := by
    apply Classical.epsilon_spec (p := fun q : ℝ² => q ∈ X ∧ q ∈ L)
    obtain ⟨q, hq⟩ := Finset.card_pos.mp (show 0 < (X.filter (fun q => q ∈ L)).card by omega)
    exact ⟨q, Finset.mem_filter.mp hq⟩
  have rich := fun L hL => (hr L hL).1
  have t0 := fun L hL => spec (hr L hL).2.1
  have t1 := fun L hL => spec (hr L hL).2.2.1
  have t2 := fun L hL => spec (hr L hL).2.2.2.1
  have hit_eq {L} (hL : L ∈ A) {p} (hp : p ∈ V0) (hpL : p ∈ L) : hit V0 L = p := by
    apply Finset.card_le_one.mp (le_of_eq (hr L hL).2.1)
    · exact Finset.mem_filter.mpr (t0 L hL)
    · exact Finset.mem_filter.mpr ⟨hp, hpL⟩
  have degree : ∀ p ∈ B, D ≤ (A.filter (fun L => hit V0 L = p)).card := by
    intro p hp
    apply (hdeg p hp).1.trans (Finset.card_le_card ?_)
    intro L hL
    obtain ⟨hLA, hpL⟩ := Finset.mem_filter.mp hL
    exact Finset.mem_filter.mpr ⟨hLA, hit_eq hLA (sB hp) hpL⟩
  obtain ⟨p, hp, hlower⟩ := many _ _ V B A (hit V0) (hit V1) (hit V2) D
    ((le_max_left _ _).trans hsize) (fun _ h => s0 (sB h))
    (fun L hL => ⟨s1 (t1 L hL).1, s2 (t2 L hL).1⟩)
    (pair_injective d01 rich t0 t1) (pair_injective d02 rich t0 t2)
    (pair_injective d12 rich t1 t2) hmass degree
  have upper := few V p A ((le_max_right _ _).trans hsize) hfive (s0 (sB hp)) rich
  suffices False by contradiction
  apply (not_lt_of_ge hlower) (lt_of_le_of_lt ?_ upper)
  apply Nat.cast_le.mpr (Finset.card_le_card ?_)
  intro L hL
  obtain ⟨hLA, hoff, ⟨J, hJ, hpJ, hxJ⟩, K, hK, hpK, hyK⟩ := Finset.mem_filter.mp hL
  refine Finset.mem_filter.mpr ⟨hLA, fun hpL => hoff (hit_eq hLA (sB hp) hpL), ?_⟩
  have ray {X : Finset ℝ²} {T : AffineSubspace ℝ ℝ²} (hT : T ∈ A)
      (hX : Disjoint V0 X) (tX : ∀ U ∈ A, hit X U ∈ X ∧ hit X U ∈ U)
      (ep : hit V0 T = p) (eq : hit X T = hit X L) :
      line[ℝ, p, hit X L] ∈ linesWithPointsFor 4 (V : Set ℝ²) := by
    have ne : p ≠ hit X L := fun e => Finset.disjoint_left.mp hX (sB hp) (e ▸ (tX L hLA).1)
    rw [OMA.R_Erdos101_erdos_101_R4.line_through (rich T hT)
      (ep ▸ (t0 T hT).2 : p ∈ T) (eq ▸ (tX T hT).2 : hit X L ∈ T) ne]
    exact rich T hT
  apply Finset.one_lt_card.mpr
  refine ⟨hit V1 L, Finset.mem_filter.mpr ⟨s1 (t1 L hLA).1, (t1 L hLA).2,
    ray hJ d01 t1 hpJ hxJ⟩, hit V2 L, Finset.mem_filter.mpr
    ⟨s2 (t2 L hLA).1, (t2 L hLA).2, ray hK d02 t2 hpK hyK⟩, ?_⟩
  exact fun e => Finset.disjoint_left.mp d12 (t1 L hLA).1 (e ▸ (t2 L hLA).1)

end OMA.R_Erdos101_erdos_101_R4_H2_R4_H2_R1
