import OMAReductions.R_Erdos101_erdos_101_R3_H2_R4

/-!
Thin a bipartite anchor grid to points with distinct row and column witnesses.
The combinatorial step is a bounded-conflict selection problem: each vertex has at
most one rival per coordinate, and a four-point line contains no pair of rivals.
Independent coin sampling followed by discarding vertices with a sampled rival
suggests the retention factor 2^12 (four prescribed successes and at most eight
prescribed failures). The other step asks whether such partial matchings can
support a linear four-line pencil at every point. The minimum pencil condition
is forced by maximizing a penalized count of surviving lines over all subsets.
-/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R4_H2_R3

open EuclideanGeometry
open scoped Classical
open OMA.R_Erdos101_erdos_101_R3_H2_R4 (four_lines_finite four_points line_through
  line_mem_four_of_subset pencil_bound)

/-- Retain four-element edges while making both coordinate maps injective. -/
def H1 : Prop :=
  ∀ {α β ι : Type} [DecidableEq α] [DecidableEq β] [DecidableEq ι]
    (W : Finset α) (A : Finset ι) (E : ι → Finset α) (f g : α → β),
    (∀ p ∈ W, (W.filter (fun q => f q = f p)).card ≤ 2 ∧
      (W.filter (fun q => g q = g p)).card ≤ 2) →
    (∀ i ∈ A, E i ⊆ W ∧ (E i).card = 4 ∧
      Set.InjOn f (E i) ∧ Set.InjOn g (E i)) →
    ∃ X ⊆ W, Set.InjOn f X ∧ Set.InjOn g X ∧
      A.card ≤ 4096 * (A.filter (fun i => E i ⊆ X)).card

/-- In a partial matching of anchor lines, at least one point has a small pencil. -/
def H2 : Prop :=
  ∀ K d : ℕ, ∃ N : ℕ, ∀ V B : Finset ℝ², N ≤ V.card →
    Disjoint V B → NonCollinearFor 5 ((V ∪ B : Finset ℝ²) : Set ℝ²) →
    B.card ^ 2 ≤ K * V.card →
    ∀ f g : ℝ² → AffineSubspace ℝ ℝ²,
      Set.InjOn f V → Set.InjOn g V → Disjoint (V.image f) (V.image g) →
      (∀ p ∈ V, p ∈ f p ∧ p ∈ g p) →
      (∀ M ∈ V.image f ∪ V.image g, ∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ M = line[ℝ, a, b]) →
      ∃ p ∈ V, d * ((four_lines_finite V).toFinset.filter (fun L => p ∈ L)).card < V.card

lemma coordinate_constraints {W : Finset ℝ²} {f : ℝ² → AffineSubspace ℝ ℝ²}
    (hmem : ∀ p ∈ W, p ∈ f p)
    (hcap : ∀ p ∈ W, (W.filter (fun q => q ∈ f p)).card ≤ 2) :
    (∀ p ∈ W, (W.filter (fun q => f q = f p)).card ≤ 2) ∧
    ∀ L ∈ linesWithPointsFor 4 (W : Set ℝ²),
      Set.InjOn f (↑(W.filter (fun p => p ∈ L)) : Set ℝ²) := by
  constructor
  · intro p hp
    apply le_trans (Finset.card_le_card _) (hcap p hp)
    intro q hq
    obtain ⟨hq, he⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨hq, he ▸ hmem q hq⟩
  · intro L hL p hp q hq he
    obtain ⟨hpW, hpL⟩ := Finset.mem_filter.mp hp
    obtain ⟨hqW, hqL⟩ := Finset.mem_filter.mp hq
    by_contra hne
    have hspan := line_through hL hpL hqL hne
    have hsub : L ≤ f p := by
      rw [← hspan]
      apply affineSpan_le.mpr
      simp only [Set.insert_subset_iff, Set.singleton_subset_iff]
      exact ⟨hmem p hpW, he.symm ▸ hmem q hqW⟩
    have hc := Finset.card_le_card (show W.filter (fun x => x ∈ L) ⊆
        W.filter (fun x => x ∈ f p) from Finset.monotone_filter_right _ (fun _ _ hx => hsub hx))
    have := four_points hL
    have := hcap p hpW
    omega

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R4.H2 := by
  classical
  intro thin small K δ hδ
  obtain ⟨s, hs⟩ := exists_nat_ge (1 / δ)
  let d := 8192 * s
  obtain ⟨N, hN⟩ := small (K * d) d
  refine ⟨max 1 (d * N), ?_⟩
  intro W B hsize hdis hnc hB M0 M1 hsep _ hlines hgrid
  by_contra! hdense
  have hw : 0 < W.card := (le_max_left 1 _).trans hsize
  let A := (four_lines_finite W).toFinset
  let E := fun L : AffineSubspace ℝ ℝ² => W.filter (fun p => p ∈ L)
  have hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (W : Set ℝ²) :=
    fun _ h => (Set.Finite.mem_toFinset _).mp h
  have hcount : W.card ^ 2 ≤ s * A.card := by
    have hδs : 1 ≤ (s : ℝ) * δ := (div_le_iff₀ hδ).mp hs
    rw [Set.ncard_eq_toFinset_card _ (four_lines_finite W)] at hdense
    have h := mul_le_mul_of_nonneg_left hdense (Nat.cast_nonneg s (α := ℝ))
    have hh := mul_le_mul_of_nonneg_right hδs (sq_nonneg (W.card : ℝ))
    change δ * (W.card : ℝ)^2 ≤ (A.card : ℝ) at hdense
    exact_mod_cast (show (W.card : ℝ)^2 ≤ (s : ℝ) * A.card by
      calc _ ≤ ((s : ℝ) * δ) * (W.card : ℝ)^2 := by simpa using hh
           _ ≤ _ := by simpa [mul_assoc, A] using h)
  have pick (M : Finset (AffineSubspace ℝ ℝ²))
      (hm : ∀ p ∈ W, ∃ L ∈ M, p ∈ L) :
      ∃ f : ℝ² → AffineSubspace ℝ ℝ², ∀ p ∈ W, f p ∈ M ∧ p ∈ f p := by
    have ha : ∀ p : ℝ², ∃ L : AffineSubspace ℝ ℝ², p ∈ W → L ∈ M ∧ p ∈ L := by
      intro p
      by_cases hp : p ∈ W
      · obtain ⟨L, hL⟩ := hm p hp
        exact ⟨L, fun _ => hL⟩
      · exact ⟨⊤, fun h => (hp h).elim⟩
    exact Classical.axiomOfChoice ha
  obtain ⟨f, hf⟩ := pick M0 (fun p hp => (hgrid p hp).1)
  obtain ⟨g, hg⟩ := pick M1 (fun p hp => (hgrid p hp).2)
  obtain ⟨hf2, hfi⟩ := coordinate_constraints (fun p hp => (hf p hp).2)
    (fun p hp => (hlines _ (Finset.mem_union_left _ (hf p hp).1)).2)
  obtain ⟨hg2, hgi⟩ := coordinate_constraints (fun p hp => (hg p hp).2)
    (fun p hp => (hlines _ (Finset.mem_union_right _ (hg p hp).1)).2)
  obtain ⟨X, hX, hfx, hgx, hkeep⟩ := thin W A E f g (fun p hp => ⟨hf2 p hp, hg2 p hp⟩)
    (fun L hL => ⟨Finset.filter_subset _ _, four_points (hA L hL), hfi L (hA L hL), hgi L (hA L hL)⟩)
  let kept := fun U : Finset ℝ² => A.filter (fun L => E L ⊆ U)
  let score := fun U : Finset ℝ² => d * (kept U).card + W.card * (W.card - U.card)
  obtain ⟨V, hVX, hmax⟩ := X.powerset.exists_max_image score ⟨X, Finset.mem_powerset.mpr Finset.Subset.rfl⟩
  have hVX := Finset.mem_powerset.mp hVX
  have hVW := hVX.trans hX
  have hbig : W.card * W.card < score X := by
    have hh := Nat.mul_le_mul_left s hkeep
    change A.card ≤ 4096 * (kept X).card at hkeep
    change s * A.card ≤ s * (4096 * (kept X).card) at hh
    dsimp [score, d]
    nlinarith [sq_pos_of_pos hw]
  have hscore := hbig.trans_le (hmax X (Finset.mem_powerset.mpr Finset.Subset.rfl))
  have hkept : ∀ L ∈ kept V, L ∈ linesWithPointsFor 4 (V : Set ℝ²) := by
    intro L hL
    obtain ⟨hLA, hsL⟩ := Finset.mem_filter.mp hL
    exact line_mem_four_of_subset hVW (hA L hLA) hsL
  have hnon : V.Nonempty := by
    by_contra! he
    have heq : kept ∅ = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro L hL
      obtain ⟨hl, hE⟩ := Finset.mem_filter.mp hL
      have h0 := Finset.card_le_card hE
      have h4 : (E L).card = 4 := four_points (hA L hl)
      rw [Finset.card_empty, h4] at h0
      omega
    simp [he, score, heq] at hscore
  have hpencil (p) (hp : p ∈ V) :
      W.card ≤ d * ((kept V).filter (fun L => p ∈ L)).card := by
    have hm := hmax (V.erase p) (Finset.mem_powerset.mpr ((Finset.erase_subset p V).trans hVX))
    have hsurv : (kept V).filter (fun L => ¬ p ∈ L) ⊆ kept (V.erase p) := by
      intro L hL
      obtain ⟨hL, hn⟩ := Finset.mem_filter.mp hL
      obtain ⟨hLA, hsub⟩ := Finset.mem_filter.mp hL
      refine Finset.mem_filter.mpr ⟨hLA, fun x hx => Finset.mem_erase.mpr ⟨?_, hsub hx⟩⟩
      exact fun he => hn (he ▸ (Finset.mem_filter.mp hx).2)
    have hc := Finset.card_le_card hsurv
    have hpart := Finset.card_filter_add_card_filter_not (s := kept V) (fun L => p ∈ L)
    have hcard := Finset.card_le_card hVW
    have hpos := Finset.card_pos.mpr ⟨p, hp⟩
    have hdiff : W.card - (V.erase p).card = W.card - V.card + 1 := by
      rw [Finset.card_erase_of_mem hp]; omega
    change d * (kept (V.erase p)).card + W.card * (W.card - (V.erase p).card) ≤
      d * (kept V).card + W.card * (W.card - V.card) at hm
    rw [hdiff, Nat.mul_add, Nat.mul_one] at hm
    have hsum := congrArg (d * ·) hpart
    rw [Nat.mul_add] at hsum
    have := Nat.mul_le_mul_left d hc
    omega
  obtain ⟨p, hp⟩ := hnon
  have hratio : W.card ≤ d * V.card := by
    have hb := pencil_bound hkept hp
    exact (hpencil p hp).trans (Nat.mul_le_mul_left _ (by omega))
  have hd : 0 < d := by
    by_contra! hz
    have : d = 0 := by omega
    rw [this, Nat.zero_mul] at hratio
    exact (Nat.not_lt_of_ge hratio) hw
  have hVN : N ≤ V.card := Nat.le_of_mul_le_mul_left
    (((le_max_right 1 _).trans hsize).trans hratio) hd
  have hB' : B.card ^ 2 ≤ K * d * V.card := by
    simpa [mul_assoc] using hB.trans (Nat.mul_le_mul_left K hratio)
  have hsubf : V.image f ⊆ M0 := by
    intro L hL
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hL
    exact (hf q (hVW hq)).1
  have hsubg : V.image g ⊆ M1 := by
    intro L hL
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hL
    exact (hg q (hVW hq)).1
  obtain ⟨q, hq, hsmall⟩ := hN V B hVN (hdis.mono_left hVW)
    (NonCollinearFor.subset (Finset.coe_subset.mpr (Finset.union_subset_union_left hVW)) hnc)
    hB' f g (hfx.mono (Finset.coe_subset.mpr hVX)) (hgx.mono (Finset.coe_subset.mpr hVX))
    (hsep.mono hsubf hsubg) (fun q hq => ⟨(hf q (hVW hq)).2, (hg q (hVW hq)).2⟩)
    (fun L hL => (hlines L (Finset.union_subset_union hsubf hsubg hL)).1)
  have hsub : kept V ⊆ (four_lines_finite V).toFinset := fun L hL =>
    (Set.Finite.mem_toFinset _).mpr (hkept L hL)
  have hh := Nat.mul_le_mul_left d (Finset.card_le_card (Finset.filter_subset_filter (fun L => q ∈ L) hsub))
  exact (not_lt_of_ge ((Finset.card_le_card hVW).trans ((hpencil q hq).trans hh))) hsmall

end OMA.R_Erdos101_erdos_101_R3_H2_R4_H2_R3
