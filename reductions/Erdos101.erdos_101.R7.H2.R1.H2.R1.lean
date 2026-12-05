import OMAReductions.R_Erdos101_erdos_101_R7_H2_R1

/-! Reduce four-point line density to a count of chords crossing four vertical strips. -/

namespace OMA.R_Erdos101_erdos_101_R7_H2_R1_H2_R1

open EuclideanGeometry
open OMA.R_Erdos101_erdos_101_R7
open scoped Classical

/-- Ordered separation for a linear four-uniform hypergraph. Partition the label
axis into a bounded number of consecutive blocks of nearly equal population.
Each edge repeating a block uses up a distinct within-block vertex pair.
Among the remaining edges, pigeonhole their four block indices. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ,
    ∀ (V I : Type) (W : Finset V) (F : Finset I) (x : V → ℝ) (E : I → Finset V),
      N ≤ W.card → η * (W.card : ℝ) ^ 2 ≤ F.card →
      (∀ t, (W.filter (fun p => x p = t)).card ≤ 4) →
      (∀ i ∈ F, E i ⊆ W ∧ (E i).card = 4) →
      (∀ i ∈ F, ∀ j ∈ F, ∀ p ∈ E i, ∀ q ∈ E i, p ≠ q → p ∈ E j → q ∈ E j → i = j) →
      ∃ a b c : ℝ, a < b ∧ b < c ∧ ∃ T ⊆ F, δ * (W.card : ℝ) ^ 2 ≤ T.card ∧
        ∀ i ∈ T, (∃ p ∈ E i, x p < a) ∧ (∃ q ∈ E i, a ≤ x q ∧ x q < b) ∧
          (∃ r ∈ E i, b ≤ x r ∧ x r < c) ∧ (∃ s ∈ E i, c ≤ x s)

/-- Sparsity of the bipartite graph between the two outer strips. An endpoint
pair is an edge when its affine interpolant takes a prescribed point value
in each of the two intervening strips. -/
def H2 : Prop :=
  ∀ η ε : ℝ, 0 < η → 0 < ε → ∃ N : ℕ,
    ∀ (W : Finset ℝ²) (lam : ℝ), N ≤ W.card → NonCollinearFor 5 (W : Set ℝ²) →
      lam ≠ 0 → lam ≠ 1 →
      (∀ f ∈ ({fun p : ℝ² => p 0, fun p => p 1, fun p => p 1 - p 0,
        fun p => p 1 - lam * p 0} : Finset (ℝ² → ℝ)),
        ∃ C : Finset ℝ, η * (W.card : ℝ) ≤ C.card ∧
          ∀ t ∈ C, 3 ≤ (W.filter (fun p => f p = t)).card) →
      ∀ a b c : ℝ, a < b → b < c →
        let chords := (W.filter (fun p => p 0 < a)) ×ˢ (W.filter (fun s => c ≤ s 0))
        let onChord := fun (p s u : ℝ²) =>
          (s 0 - p 0) * (u 1 - p 1) = (s 1 - p 1) * (u 0 - p 0)
        ((chords.filter (fun ps =>
          (∃ q ∈ W, a ≤ q 0 ∧ q 0 < b ∧ onChord ps.1 ps.2 q) ∧
          (∃ r ∈ W, b ≤ r 0 ∧ r 0 < c ∧ onChord ps.1 ps.2 r))).card : ℝ) <
          ε * (W.card : ℝ) ^ 2

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R7_H2_R1.H2 := by
  intro separate sparse η hη
  obtain ⟨δ, hδ, N₁, hsep⟩ := separate η hη
  obtain ⟨N₂, hbound⟩ := sparse η δ hη hδ
  refine ⟨max N₁ N₂, ?_⟩
  intro W lam hN hnc h0 h1 Cx Cy Cd Cl hx _ hy _ hd _ hl _ hfx hfy hfd hfl
  by_contra! hdense
  let F := (four_lines_finite W).toFinset
  let E := fun L : AffineSubspace ℝ ℝ² => W.filter (fun p => p ∈ L)
  have memF {L} : L ∈ F ↔ L ∈ linesWithPointsFor 4 (W : Set ℝ²) := Set.Finite.mem_toFinset _
  have hF : F.card = (linesWithPointsFor 4 (W : Set ℝ²)).ncard :=
    (Set.ncard_eq_toFinset_card _ (four_lines_finite W)).symm
  obtain ⟨a, b, c, hab, hbc, T, hTF, hT, hcuts⟩ :=
    hsep ℝ² (AffineSubspace ℝ ℝ²) W F (fun p => p 0) E ((le_max_left ..).trans hN)
      (hF.symm ▸ hdense) (R_Erdos101_erdos_101_R7_H2_R1.vertical_fiber_le_four hnc)
      (fun i hi => ⟨Finset.filter_subset _ _, four_points (memF.mp hi)⟩)
      (fun i hi j hj p hpi q hqi hpq hpj hqj =>
        (line_through (memF.mp hi) (Finset.mem_filter.mp hpi).2
          (Finset.mem_filter.mp hqi).2 hpq).symm.trans
        (line_through (memF.mp hj) (Finset.mem_filter.mp hpj).2
          (Finset.mem_filter.mp hqj).2 hpq))
  have hpencils : ∀ f ∈ ({fun p : ℝ² => p 0, fun p => p 1, fun p => p 1 - p 0,
      fun p => p 1 - lam * p 0} : Finset (ℝ² → ℝ)),
      ∃ C : Finset ℝ, η * (W.card : ℝ) ≤ C.card ∧
        ∀ t ∈ C, 3 ≤ (W.filter (fun p => f p = t)).card := by
    intro f hf
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨Cx, hx, fun t ht => (hfx t ht).1⟩
    · exact ⟨Cy, hy, fun t ht => (hfy t ht).1⟩
    · exact ⟨Cd, hd, fun t ht => (hfd t ht).1⟩
    · exact ⟨Cl, hl, fun t ht => (hfl t ht).1⟩
  have hub := hbound W lam ((le_max_right ..).trans hN) hnc h0 h1 hpencils a b c hab hbc
  dsimp only at hub
  choose p hp ha using fun (L : T) => (hcuts L L.property).1
  choose s hs hsc using fun (L : T) => (hcuts L L.property).2.2.2
  have hps (L : T) : p L ≠ s L := by
    intro he
    have := ha L
    rw [he] at this
    linarith [hsc L]
  have hline (L : T) : line[ℝ, p L, s L] = L.val :=
    line_through (memF.mp (hTF L.property)) (Finset.mem_filter.mp (hp L)).2
      (Finset.mem_filter.mp (hs L)).2 (hps L)
  have hdet (L : T) (u : ℝ²) (hu : u ∈ E L) :
      (s L 0 - p L 0) * (u 1 - p L 1) = (s L 1 - p L 1) * (u 0 - p L 0) := by
    apply sub_eq_zero.mp
    apply (collinear_triple_iff_det_zero ..).mp
    apply (mem_line_iff_collinear_triple (hps L)).mp
    rw [hline]
    exact (Finset.mem_filter.mp hu).2
  let endpoints (L : T) := (p L, s L)
  have hinj : Function.Injective endpoints := by
    intro L M he
    have he₁ : p L = p M := congrArg Prod.fst he
    have he₂ : s L = s M := congrArg Prod.snd he
    apply Subtype.ext
    rw [← hline L, ← hline M, he₁, he₂]
  refine (not_lt_of_ge hT) (lt_of_le_of_lt (Nat.cast_le.mpr ?_) hub)
  rw [← Finset.card_attach (s := T)]
  refine Finset.card_le_card_of_injOn endpoints ?_ hinj.injOn
  intro L _
  obtain ⟨q, hq, hqa, hqb⟩ := (hcuts L L.property).2.1
  obtain ⟨r, hr, hrb, hrc⟩ := (hcuts L L.property).2.2.1
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (hp L)).1, ha L⟩,
       Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (hs L)).1, hsc L⟩⟩,
     ⟨q, (Finset.mem_filter.mp hq).1, hqa, hqb, hdet L q hq⟩,
     ⟨r, (Finset.mem_filter.mp hr).1, hrb, hrc, hdet L r hr⟩⟩

end OMA.R_Erdos101_erdos_101_R7_H2_R1_H2_R1
