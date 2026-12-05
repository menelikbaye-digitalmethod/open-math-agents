import OMAReductions.R_Erdos101_erdos_101_R7_H2_R2

/-! Reduce oblique four-point lines to repeated secant slopes on a graph
with four injective projections. -/

namespace OMA.R_Erdos101_erdos_101_R7_H2_R2_H2_R1

open EuclideanGeometry OMA.R_Erdos101_erdos_101_R7
open scoped Classical Finset

/-- Select one representative independently in each fiber of each projection,
then intersect the four transversals. A four-element block survives all
sixteen choices with probability at least four to the power minus sixteen. -/
def H1 : Prop :=
  ∀ (α ι : Type) (W : Finset α) (I : Finset ι) (E : ι → Finset α) (π : Fin 4 → α → ℝ),
    (∀ j c, (W.filter (fun p => π j p = c)).card ≤ 4) →
    (∀ i ∈ I, E i ⊆ W ∧ (E i).card = 4 ∧ ∀ j, Set.InjOn (π j) (E i)) →
    ∃ V ⊆ W, (∀ j, Set.InjOn (π j) V) ∧
      ∃ G ⊆ I, (∀ i ∈ G, E i ⊆ V) ∧ I.card ≤ 4 ^ 16 * G.card

/-- Count pairs of arguments whose secant agrees with a partial function at
four arguments. The function, its sum with the identity, and its difference
with the scaled identity are all injective on the domain. -/
def H2 : Prop :=
  ∀ δ ε : ℝ, 0 < δ → 0 < ε → ∃ N : ℕ,
    ∀ U W : Finset ℝ², N ≤ U.card → W ⊆ U → NonCollinearFor 5 (U : Set ℝ²) →
      δ * (U.card : ℝ) ≤ W.card →
      ∀ lam : ℝ, lam ≠ 0 → lam ≠ -1 →
      (∀ j : Fin 4,
        let π : Fin 4 → ℝ² → ℝ := ![fun p => p 0, fun p => p 1,
          fun p => p 0 + p 1, fun p => p 1 - lam * p 0]
        ∃ C : Finset ℝ, δ * (U.card : ℝ) ≤ C.card ∧
          ∀ c ∈ C, 3 ≤ (U.filter (fun p => π j p = c)).card) →
      (∀ p ∈ W, ∃ A : Finset (AffineSubspace ℝ ℝ²), δ * (W.card : ℝ) ≤ A.card ∧
        ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (W : Set ℝ²)) →
      ∀ (X : Finset ℝ) (f : ℝ → ℝ), (∀ x ∈ X, !₂[x, f x] ∈ W) →
        Set.InjOn f X → Set.InjOn (fun x => x + f x) X →
        Set.InjOn (fun x => f x - lam * x) X →
        (((X ×ˢ X).filter (fun ab => ab.1 ≠ ab.2 ∧
          4 ≤ (X.filter (fun t => (ab.2 - ab.1) * (f t - f ab.1) =
            (f ab.2 - f ab.1) * (t - ab.1))).card)).card : ℝ) < ε * (W.card : ℝ) ^ 2

lemma fiber_bound {U W : Finset ℝ²} (hWU : W ⊆ U)
    (hnc : NonCollinearFor 5 (U : Set ℝ²)) (g : ℝ² → ℝ) (c : ℝ)
    (hcol : Collinear ℝ {p | g p = c}) :
    (W.filter (fun p => g p = c)).card ≤ 4 := by
  by_contra! h
  obtain ⟨T, hT, hcard⟩ := Finset.exists_subset_card_eq (show 5 ≤ _ from h)
  exact hnc T (fun _ hp => hWU (Finset.mem_filter.mp (hT hp)).1) T.finite_toSet
    (by simpa using hcard) (hcol.subset fun _ hp => (Finset.mem_filter.mp (hT hp)).2)

lemma vertical_collinear (c : ℝ) : Collinear ℝ {p : ℝ² | p 0 = c} := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨!₂[c, 0], !₂[0, 1], fun p hp => ⟨p 1, ?_⟩⟩
  apply r2_ext <;> simp_all [vadd_eq_add]

lemma graph_collinear (m c : ℝ) : Collinear ℝ {p : ℝ² | p 1 = m * p 0 + c} := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨!₂[0, c], !₂[1, m], fun p hp => ⟨p 0, ?_⟩⟩
  apply r2_ext <;> simp_all [vadd_eq_add, mul_comm]

lemma count_secants (W V : Finset ℝ²) (F : Finset (AffineSubspace ℝ ℝ²))
    (hfour : ∀ L ∈ F, L ∈ linesWithPointsFor 4 (W : Set ℝ²))
    (hkeep : ∀ L ∈ F, W.filter (fun p => p ∈ L) ⊆ V)
    (hx : Set.InjOn (fun p : ℝ² => p 0) V)
    (f : ℝ → ℝ) (hf : ∀ p ∈ V, f (p 0) = p 1) :
    let X := V.image (fun p => p 0)
    F.card ≤ ((X ×ˢ X).filter (fun ab => ab.1 ≠ ab.2 ∧
      4 ≤ (X.filter (fun t => (ab.2 - ab.1) * (f t - f ab.1) =
        (f ab.2 - f ab.1) * (t - ab.1))).card)).card := by
  intro X
  let pairs := (X ×ˢ X).filter (fun ab => ab.1 ≠ ab.2 ∧
      4 ≤ (X.filter (fun t => (ab.2 - ab.1) * (f t - f ab.1) =
        (f ab.2 - f ab.1) * (t - ab.1))).card)
  let graph (x : ℝ) : ℝ² := !₂[x, f x]
  have hg (p : ℝ²) (hp : p ∈ V) : graph (p 0) = p := by
    apply r2_ext <;> simp [graph, hf p hp]
  suffices F ⊆ pairs.image (fun ab => line[ℝ, graph ab.1, graph ab.2]) from
    (Finset.card_le_card this).trans Finset.card_image_le
  intro L hL
  obtain ⟨a, ha, b, hb, hab, he⟩ := (hfour L hL).1
  have haL : a ∈ L := he ▸ left_mem_affineSpan_pair ℝ a b
  have hbL : b ∈ L := he ▸ right_mem_affineSpan_pair ℝ a b
  let T := W.filter (fun p => p ∈ L)
  have hTV : T ⊆ V := hkeep L hL
  have haV := hTV (Finset.mem_filter.mpr ⟨ha, haL⟩)
  have hbV := hTV (Finset.mem_filter.mpr ⟨hb, hbL⟩)
  refine Finset.mem_image.mpr ⟨(a 0, b 0), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨Finset.mem_image_of_mem _ haV, Finset.mem_image_of_mem _ hbV⟩,
    fun eq => hab (hx haV hbV eq), ?_⟩, ?_⟩
  · calc
      4 = T.card := (four_points (hfour L hL)).symm
      _ = (T.image (fun p => p 0)).card :=
        (Finset.card_image_of_injOn (hx.mono (Finset.coe_subset.mpr hTV))).symm
      _ ≤ _ := by
        apply Finset.card_le_card
        intro t ht
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ht
        refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (hTV hp), ?_⟩
        change (b 0 - a 0) * (f (p 0) - f (a 0)) = (f (b 0) - f (a 0)) * (p 0 - a 0)
        rw [hf _ (hTV hp), hf _ haV, hf _ hbV]
        apply sub_eq_zero.mp
        apply (collinear_triple_iff_det_zero a b p).mp
        apply (mem_line_iff_collinear_triple hab).mp
        rw [he]
        exact (Finset.mem_filter.mp hp).2
  · change line[ℝ, graph (a 0), graph (b 0)] = L
    rw [hg a haV, hg b hbV]
    exact he

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R7_H2_R2.H2 := by
  intro hselect hsec δ hδ
  let K : ℕ := 4 ^ 16
  have hK : (0 : ℝ) < K := Nat.cast_pos.mpr (pow_pos (by decide : 0 < (4 : ℕ)) 16)
  obtain ⟨N, hN⟩ := hsec δ (δ / K) hδ (div_pos hδ hK)
  refine ⟨N, ?_⟩
  intro U W hU hWU hnc hsize lam hl0 hl1 hA hB hS hD hdeg F hF
  let π : Fin 4 → ℝ² → ℝ := ![fun p => p 0, fun p => p 1, fun p => p 0 + p 1,
    fun p => p 1 - lam * p 0]
  have hc (j : Fin 4) (c : ℝ) : (W.filter (fun p => π j p = c)).card ≤ 4 := by
    apply fiber_bound hWU hnc
    fin_cases j
    · exact vertical_collinear c
    · apply (graph_collinear 0 c).subset
      intro p (hp : p 1 = c)
      change p 1 = 0 * p 0 + c
      simpa using hp
    · apply (graph_collinear (-1) c).subset
      intro p (hp : p 0 + p 1 = c)
      change p 1 = -1 * p 0 + c
      linarith
    · apply (graph_collinear lam c).subset
      intro p (hp : p 1 - lam * p 0 = c)
      change p 1 = lam * p 0 + c
      linarith
  let E (L : AffineSubspace ℝ ℝ²) := W.filter (fun p => p ∈ L)
  have hblocks (L) (hL : L ∈ F) : E L ⊆ W ∧ (E L).card = 4 ∧ ∀ j, Set.InjOn (π j) (E L) := by
    refine ⟨Finset.filter_subset _ _, four_points (hF L hL).1, ?_⟩
    intro j p hp q hq eq
    by_contra ne
    obtain ⟨hpW, hpL⟩ := Finset.mem_filter.mp hp
    obtain ⟨hqW, hqL⟩ := Finset.mem_filter.mp hq
    obtain ⟨n0, n1, ns, nd⟩ := (hF L hL).2 p hpW q hqW hpL hqL ne
    fin_cases j
    · exact n0 eq
    · exact n1 eq
    · exact ns eq
    · exact nd eq
  obtain ⟨V, hVW, hinj, G, hGF, hkeep, hcount⟩ := hselect _ _ W F E π hc hblocks
  let X := V.image (fun p => p 0)
  have hx : Set.InjOn (fun p : ℝ² => p 0) V := hinj 0
  let f (x : ℝ) := (Function.invFunOn (fun p : ℝ² => p 0) (V : Set ℝ²) x) 1
  have hf (p : ℝ²) (hp : p ∈ V) : f (p 0) = p 1 :=
    congrArg (fun q : ℝ² => q 1) (hx.leftInvOn_invFunOn hp)
  have hgraph : ∀ x ∈ X, !₂[x, f x] ∈ W := by
    intro x hxX
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hxX
    rw [hf p hp, show !₂[p 0, p 1] = p from r2_ext rfl rfl]
    exact hVW hp
  have hinherit (j : Fin 4) (g : ℝ → ℝ) (hg : ∀ p ∈ V, g (p 0) = π j p) : Set.InjOn g X := by
    intro x hX y hY heq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hX
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hY
    rw [hg p hp, hg q hq] at heq
    exact congrArg (fun r : ℝ² => r 0) (hinj j hp hq heq)
  have hpencils : ∀ j : Fin 4, ∃ C : Finset ℝ, δ * (U.card : ℝ) ≤ C.card ∧
      ∀ c ∈ C, 3 ≤ (U.filter (fun p => π j p = c)).card := by
    intro j
    fin_cases j
    · exact hA
    · exact hB
    · exact hS
    · obtain ⟨D, hDc, hD⟩ := hD
      refine ⟨D, hDc, fun c hc => ?_⟩
      change 3 ≤ (U.filter (fun p => p 1 - lam * p 0 = c)).card
      simpa only [sub_eq_iff_eq_add, add_comm c] using hD c hc
  have hbound := hN U W hU hWU hnc hsize lam hl0 hl1 hpencils hdeg X f hgraph
    (hinherit 1 f hf)
    (hinherit 2 _ (fun p hp => congrArg (fun y => p 0 + y) (hf p hp)))
    (hinherit 3 _ (fun p hp => congrArg (fun y => y - lam * p 0) (hf p hp)))
  have hencode := count_secants W V G (fun L h => (hF L (hGF h)).1) hkeep hx f hf
  have hsmall := lt_of_le_of_lt (Nat.cast_le.mpr hencode) hbound
  have hnat : F.card ≤ K * G.card := hcount
  calc
    (F.card : ℝ) ≤ (↑(K * G.card) : ℝ) := Nat.cast_le.mpr hnat
    _ = (K : ℝ) * G.card := Nat.cast_mul K G.card
    _ < (K : ℝ) * ((δ / K) * (W.card : ℝ) ^ 2) := mul_lt_mul_of_pos_left hsmall hK
    _ = _ := by rw [← mul_assoc, mul_div_cancel₀ δ hK.ne']

end OMA.R_Erdos101_erdos_101_R7_H2_R2_H2_R1
