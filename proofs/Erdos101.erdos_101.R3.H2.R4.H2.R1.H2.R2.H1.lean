import OMAReductions.R_Erdos101_erdos_101_R3_H2_R4_H2_R1_H2_R2

namespace OMA.S101an

open EuclideanGeometry
open scoped Classical
open OMA.R_Erdos101_erdos_101_R3_H2_R4 (four_lines_finite four_points line_through)

lemma four_cases : ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide

/-- A line spanned by two points is recovered from any two distinct points on it. -/
lemma span_eq_of_mem {L : AffineSubspace ℝ ℝ²} {u v p b : ℝ²} (hL : L = line[ℝ,u,v])
    (hp : p ∈ L) (hb : b ∈ L) (hne : p ≠ b) : line[ℝ,p,b] = L := by
  subst hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hb hne

/-- An anchor of the first secant is never an anchor of the second secant. -/
lemma cross_ne {V B : Finset ℝ²} {f g : ℝ² → AffineSubspace ℝ ℝ²} {a : ℝ² → Fin 4 → ℝ²}
    (hdis : Disjoint V B) (hfg : Disjoint (V.image f) (V.image g))
    (hp : ∀ p ∈ V, p ∈ f p ∧ p ∈ g p)
    (ha : ∀ p ∈ V, (∀ j, a p j ∈ B) ∧ f p = line[ℝ,a p 0,a p 1] ∧ g p = line[ℝ,a p 2,a p 3])
    {p : ℝ²} (hpV : p ∈ V) {i j : Fin 4} (hi : i = 0 ∨ i = 1) (hj : j = 2 ∨ j = 3) :
    a p i ≠ a p j := by
  obtain ⟨hB, hfe, hge⟩ := ha p hpV
  have hbi : a p i ∈ f p := by
    rw [hfe]
    rcases hi with rfl | rfl
    · exact left_mem_affineSpan_pair ℝ _ _
    · exact right_mem_affineSpan_pair ℝ _ _
  have hbj : a p j ∈ g p := by
    rw [hge]
    rcases hj with rfl | rfl
    · exact left_mem_affineSpan_pair ℝ _ _
    · exact right_mem_affineSpan_pair ℝ _ _
  intro h
  have hpb : p ≠ a p i := ne_of_mem_of_not_mem hpV (Finset.disjoint_right.mp hdis (hB i))
  have hbj' : a p i ∈ g p := by rw [h]; exact hbj
  have e1 : line[ℝ, p, a p i] = f p := span_eq_of_mem hfe (hp p hpV).1 hbi hpb
  have e2 : line[ℝ, p, a p i] = g p := span_eq_of_mem hge (hp p hpV).2 hbj' hpb
  have e3 : f p = g p := e1.symm.trans e2
  have m1 : f p ∈ V.image f := Finset.mem_image_of_mem f hpV
  have m2 : f p ∈ V.image g := by rw [e3]; exact Finset.mem_image_of_mem g hpV
  exact Finset.disjoint_left.mp hfg m1 m2

/-- The four anchors of one point are pairwise distinct. -/
lemma anchors_inj {V B : Finset ℝ²} {f g : ℝ² → AffineSubspace ℝ ℝ²} {a : ℝ² → Fin 4 → ℝ²}
    (hdis : Disjoint V B) (hfg : Disjoint (V.image f) (V.image g))
    (hp : ∀ p ∈ V, p ∈ f p ∧ p ∈ g p)
    (ha : ∀ p ∈ V, (∀ j, a p j ∈ B) ∧ f p = line[ℝ,a p 0,a p 1] ∧ g p = line[ℝ,a p 2,a p 3])
    (hne : ∀ p ∈ V, a p 0 ≠ a p 1 ∧ a p 2 ≠ a p 3)
    {p : ℝ²} (hpV : p ∈ V) : Function.Injective (a p) := by
  obtain ⟨h01, h23⟩ := hne p hpV
  have c02 : a p 0 ≠ a p 2 := cross_ne hdis hfg hp ha hpV (Or.inl rfl) (Or.inl rfl)
  have c03 : a p 0 ≠ a p 3 := cross_ne hdis hfg hp ha hpV (Or.inl rfl) (Or.inr rfl)
  have c12 : a p 1 ≠ a p 2 := cross_ne hdis hfg hp ha hpV (Or.inr rfl) (Or.inl rfl)
  have c13 : a p 1 ≠ a p 3 := cross_ne hdis hfg hp ha hpV (Or.inr rfl) (Or.inr rfl)
  intro i j hij
  rcases four_cases i with rfl | rfl | rfl | rfl <;>
    rcases four_cases j with rfl | rfl | rfl | rfl <;>
    first
      | rfl
      | exact (h01 hij).elim
      | exact (h01 hij.symm).elim
      | exact (h23 hij).elim
      | exact (h23 hij.symm).elim
      | exact (c02 hij).elim
      | exact (c02 hij.symm).elim
      | exact (c03 hij).elim
      | exact (c03 hij.symm).elim
      | exact (c12 hij).elim
      | exact (c12 hij.symm).elim
      | exact (c13 hij).elim
      | exact (c13 hij.symm).elim

/-- Points whose secant has a prescribed endpoint inject into the other endpoints. -/
lemma fiber_le {V B : Finset ℝ²} {f : ℝ² → AffineSubspace ℝ ℝ²} {c d : ℝ² → ℝ²}
    (hf : Set.InjOn f V)
    (hc : ∀ p ∈ V, c p ∈ B ∧ d p ∈ B ∧ f p = line[ℝ, c p, d p]) (b : ℝ²) :
    (V.filter (fun x => c x = b ∨ d x = b)).card ≤ B.card := by
  have hinj : Set.InjOn f (V.filter (fun x => c x = b ∨ d x = b) : Finset ℝ²) :=
    hf.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))
  rw [← Finset.card_image_of_injOn hinj]
  refine (Finset.card_le_card ?_).trans
    (Finset.card_image_le (s := B) (f := fun w => line[ℝ, b, w]))
  intro M hM
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hM
  obtain ⟨hxV, hxb⟩ := Finset.mem_filter.mp hx
  obtain ⟨hcB, hdB, hfx⟩ := hc x hxV
  rcases hxb with h | h
  · refine Finset.mem_image.mpr ⟨d x, hdB, ?_⟩
    show line[ℝ, b, d x] = f x
    rw [hfx, h]
  · refine Finset.mem_image.mpr ⟨c x, hcB, ?_⟩
    show line[ℝ, b, c x] = f x
    rw [hfx, h, Set.pair_comm]

/-- A given anchor occurs at at most twice as many points as there are anchors. -/
lemma anchor_fiber_le {V B : Finset ℝ²} {f g : ℝ² → AffineSubspace ℝ ℝ²}
    {a : ℝ² → Fin 4 → ℝ²} (hf : Set.InjOn f V) (hg : Set.InjOn g V)
    (ha : ∀ p ∈ V, (∀ j, a p j ∈ B) ∧ f p = line[ℝ,a p 0,a p 1] ∧ g p = line[ℝ,a p 2,a p 3])
    (b : ℝ²) : (V.filter (fun x => ∃ j, a x j = b)).card ≤ 2 * B.card := by
  have h1 : (V.filter (fun x => a x 0 = b ∨ a x 1 = b)).card ≤ B.card :=
    fiber_le (c := fun p => a p 0) (d := fun p => a p 1) hf
      (fun p hp => ⟨(ha p hp).1 0, (ha p hp).1 1, (ha p hp).2.1⟩) b
  have h2 : (V.filter (fun x => a x 2 = b ∨ a x 3 = b)).card ≤ B.card :=
    fiber_le (c := fun p => a p 2) (d := fun p => a p 3) hg
      (fun p hp => ⟨(ha p hp).1 2, (ha p hp).1 3, (ha p hp).2.2⟩) b
  have hsub : V.filter (fun x => ∃ j, a x j = b) ⊆
      V.filter (fun x => a x 0 = b ∨ a x 1 = b) ∪
        V.filter (fun x => a x 2 = b ∨ a x 3 = b) := by
    intro x hx
    obtain ⟨hxV, j, hj⟩ := Finset.mem_filter.mp hx
    rcases four_cases j with rfl | rfl | rfl | rfl
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxV, Or.inl hj⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxV, Or.inr hj⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxV, Or.inl hj⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxV, Or.inr hj⟩)
  have h3 := Finset.card_le_card hsub
  have h4 := Finset.card_union_le (V.filter (fun x => a x 0 = b ∨ a x 1 = b))
    (V.filter (fun x => a x 2 = b ∨ a x 3 = b))
  omega

/-- The counting core: few four-point lines carry a repeated anchor. -/
lemma count_core {V B : Finset ℝ²} {f g : ℝ² → AffineSubspace ℝ ℝ²} {a : ℝ² → Fin 4 → ℝ²}
    (hdis : Disjoint V B) (hf : Set.InjOn f V) (hg : Set.InjOn g V)
    (hfg : Disjoint (V.image f) (V.image g))
    (hp : ∀ p ∈ V, p ∈ f p ∧ p ∈ g p)
    (ha : ∀ p ∈ V, (∀ j, a p j ∈ B) ∧ f p = line[ℝ,a p 0,a p 1] ∧ g p = line[ℝ,a p 2,a p 3])
    (hne : ∀ p ∈ V, a p 0 ≠ a p 1 ∧ a p 2 ≠ a p 3) :
    (((four_lines_finite V).toFinset).filter
      (fun L => ¬ Set.InjOn (fun x : ℝ² × Fin 4 => a x.1 x.2)
        {x | x.1 ∈ V ∧ x.1 ∈ L})).card ≤ 8 * B.card * V.card := by
  have hsub : ((four_lines_finite V).toFinset).filter
      (fun L => ¬ Set.InjOn (fun x : ℝ² × Fin 4 => a x.1 x.2)
        {x | x.1 ∈ V ∧ x.1 ∈ L}) ⊆
      (V ×ˢ (Finset.univ : Finset (Fin 4))).biUnion (fun xi =>
        (V.filter (fun y => ∃ j, a y j = a xi.1 xi.2)).image
          (fun y => line[ℝ, xi.1, y])) := by
    intro L hL
    obtain ⟨hLA, hnot⟩ := Finset.mem_filter.mp hL
    have hL4 : L ∈ linesWithPointsFor 4 (V : Set ℝ²) := (Set.Finite.mem_toFinset _).mp hLA
    unfold Set.InjOn at hnot
    push Not at hnot
    obtain ⟨⟨p, i⟩, ⟨hpV, hpL⟩, ⟨q, i'⟩, ⟨hqV, hqL⟩, heq, hxy⟩ := hnot
    have heq' : a p i = a q i' := heq
    have hpq : p ≠ q := by
      intro hpq'
      have heq2 : a p i = a p i' := by rw [heq', hpq']
      have hii : i = i' := anchors_inj hdis hfg hp ha hne hpV heq2
      exact hxy (by rw [hpq', hii])
    refine Finset.mem_biUnion.mpr ⟨(p, i), Finset.mem_product.mpr ⟨hpV, Finset.mem_univ _⟩, ?_⟩
    exact Finset.mem_image.mpr
      ⟨q, Finset.mem_filter.mpr ⟨hqV, i', heq'.symm⟩, line_through hL4 hpL hqL hpq⟩
  calc (((four_lines_finite V).toFinset).filter
      (fun L => ¬ Set.InjOn (fun x : ℝ² × Fin 4 => a x.1 x.2)
        {x | x.1 ∈ V ∧ x.1 ∈ L})).card
      ≤ ((V ×ˢ (Finset.univ : Finset (Fin 4))).biUnion (fun xi =>
        (V.filter (fun y => ∃ j, a y j = a xi.1 xi.2)).image
          (fun y => line[ℝ, xi.1, y]))).card := Finset.card_le_card hsub
    _ ≤ ∑ xi ∈ V ×ˢ (Finset.univ : Finset (Fin 4)),
          ((V.filter (fun y => ∃ j, a y j = a xi.1 xi.2)).image
            (fun y => line[ℝ, xi.1, y])).card := Finset.card_biUnion_le
    _ ≤ ∑ _xi ∈ V ×ˢ (Finset.univ : Finset (Fin 4)), 2 * B.card :=
        Finset.sum_le_sum (fun xi _ =>
          Finset.card_image_le.trans (anchor_fiber_le hf hg ha _))
    _ = 8 * B.card * V.card := by
        rw [Finset.sum_const, Finset.card_product, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul]
        ring

lemma solution_aux : OMA.R_Erdos101_erdos_101_R3_H2_R4_H2_R1_H2_R2.H1 := by
  intro V B f g hdis hf hg hfg hp hsec
  have h1 : ∀ p : ℝ², ∃ u v : ℝ², p ∈ V →
      (u ∈ B ∧ v ∈ B ∧ u ≠ v ∧ f p = line[ℝ,u,v]) := by
    intro p
    by_cases hpV : p ∈ V
    · obtain ⟨u, hu, v, hv, huv, he⟩ :=
        hsec (f p) (Finset.mem_union_left _ (Finset.mem_image_of_mem f hpV))
      exact ⟨u, v, fun _ => ⟨hu, hv, huv, he⟩⟩
    · exact ⟨p, p, fun h => absurd h hpV⟩
  have h2 : ∀ p : ℝ², ∃ u v : ℝ², p ∈ V →
      (u ∈ B ∧ v ∈ B ∧ u ≠ v ∧ g p = line[ℝ,u,v]) := by
    intro p
    by_cases hpV : p ∈ V
    · obtain ⟨u, hu, v, hv, huv, he⟩ :=
        hsec (g p) (Finset.mem_union_right _ (Finset.mem_image_of_mem g hpV))
      exact ⟨u, v, fun _ => ⟨hu, hv, huv, he⟩⟩
    · exact ⟨p, p, fun h => absurd h hpV⟩
  choose u v huv using h1
  choose u' v' huv' using h2
  let a : ℝ² → Fin 4 → ℝ² := fun p => ![u p, v p, u' p, v' p]
  have ha : ∀ p ∈ V, (∀ j, a p j ∈ B) ∧ f p = line[ℝ,a p 0,a p 1] ∧
      g p = line[ℝ,a p 2,a p 3] := by
    intro p hpV
    obtain ⟨hu, hv, _, hfe⟩ := huv p hpV
    obtain ⟨hu', hv', _, hge⟩ := huv' p hpV
    refine ⟨?_, hfe, hge⟩
    intro j
    rcases four_cases j with rfl | rfl | rfl | rfl
    · exact hu
    · exact hv
    · exact hu'
    · exact hv'
  have hne : ∀ p ∈ V, a p 0 ≠ a p 1 ∧ a p 2 ≠ a p 3 :=
    fun p hpV => ⟨(huv p hpV).2.2.1, (huv' p hpV).2.2.1⟩
  exact ⟨a, ha, count_core hdis hf hg hfg hp ha hne⟩

end OMA.S101an

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R4_H2_R1_H2_R2.H1 :=
  OMA.S101an.solution_aux
