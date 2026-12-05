import OMAReductions.R_Erdos651_erdos_651_R1_H1_R1_H1_R1_H2_R1

/-!
Middle-cluster selection from the two signed cones in Proposition 3.1 and the
following chain and antichain argument of Pohoata and Zakharov, Convex polytopes
from fewer points, Section 3. https://arxiv.org/html/2208.04878#S3
-/

namespace OMA.Erdos651ClusterOrder

open scoped Affine

open Finset in
/-- A finite strict partial order has a chain or an antichain with size at least the
square root of the number of points, by longest-chain ranks. -/
theorem exists_chain_or_antichain_square {V : Type*} (S : Finset V) (r : V → V → Prop)
    (hirr : ∀ x ∈ S, ¬ r x x) (htrans : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, r x y → r y z → r x z) :
    ∃ T ⊆ S, S.card ≤ T.card ^ 2 ∧ (IsChain r (T : Set V) ∨ IsAntichain r (T : Set V)) := by
  classical
  obtain ⟨T, hT, hmax⟩ := exists_max_image (S.powerset.filter fun T : Finset V =>
    IsChain r (T : Set V) ∨ IsAntichain r (T : Set V)) card ⟨∅, by simp⟩
  let below (x : V) := S.powerset.filter fun D : Finset V => IsChain r (D : Set V) ∧ ∀ y ∈ D, r y x
  let rank (x : V) := (below x).sup card
  have ext {x : V} (hx : x ∈ S) : ∃ D : Finset V, D.card = rank x ∧ x ∉ D ∧ insert x D ⊆ S ∧
      IsChain r (↑(insert x D) : Set V) ∧ ∀ y ∈ D, r y x := by
    obtain ⟨D, hD, hb⟩ := exists_max_image (below x) card ⟨∅, by simp [below]⟩
    have h := hD
    simp only [below, mem_filter, mem_powerset] at h
    exact ⟨D, le_antisymm (le_sup hD) (Finset.sup_le hb), fun hxD => hirr x hx (h.2.2 x hxD),
      insert_subset hx h.1, by rw [coe_insert]; exact h.2.1.insert fun y hy _ => Or.inr (h.2.2 y hy), h.2.2⟩
  have rank_lt {x y : V} (hx : x ∈ S) (hy : y ∈ S) (hxy : r x y) : rank x < rank y := by
    obtain ⟨D, hc, hxD, hS, hch, hb⟩ := ext hx
    have hle : (insert x D).card ≤ rank y := le_sup (mem_filter.2 ⟨mem_powerset.2 hS, hch, by
      simp only [Finset.mem_insert, forall_eq_or_imp]
      exact ⟨hxy, fun z hz => htrans z (hS (Finset.mem_insert_of_mem hz)) x hx y hy (hb z hz) hxy⟩⟩)
    rw [card_insert_of_notMem hxD] at hle
    omega
  have maps_to (x : V) (hx : x ∈ S) : rank x ∈ range T.card := by
    obtain ⟨D, hc, hxD, hS, hch, -⟩ := ext hx
    have hle := hmax _ (mem_filter.2 ⟨mem_powerset.2 hS, Or.inl hch⟩)
    rw [card_insert_of_notMem hxD] at hle
    exact mem_range.2 (by omega)
  have := card_le_mul_card_image_of_maps_to maps_to T.card fun b _ =>
    hmax _ (mem_filter.2 ⟨mem_powerset.2 (filter_subset _ _), Or.inr fun x hx y hy _ hxy => by
      obtain ⟨hx, h1⟩ := mem_filter.1 hx
      obtain ⟨hy, h2⟩ := mem_filter.1 hy
      exact (rank_lt hx hy hxy).ne (h1.trans h2.symm)⟩)
  exact ⟨T, mem_powerset.1 (mem_filter.1 hT).1, by simpa [sq] using this, (mem_filter.1 hT).2⟩

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

open Set in
/-- A finite set on the positive side of a convex set admits a large subset
whose secants all avoid it, or all avoid the other separated set. -/
theorem select_middle_cluster (S : Finset V) (P Q : Set V) (f : V →ᵃ[ℝ] ℝ) (hPc : Convex ℝ P)
    (hS : ∀ x ∈ S, 0 < f x) (hP : ∀ z ∈ P, f z ≤ 0)
    (hsep : ∀ x ∈ S, ∀ y : V, ∀ u ∈ P, ∀ d ∈ Q, u ∈ line[ℝ, x, y] → d ∈ line[ℝ, x, y] → False) :
    ∃ T ⊆ S, S.card ≤ T.card ^ 2 ∧
      ((∀ x ∈ T, ∀ y ∈ T, x ≠ y → Disjoint (line[ℝ, x, y] : Set V) P) ∨
       (∀ x ∈ T, ∀ y ∈ T, x ≠ y → Disjoint (line[ℝ, x, y] : Set V) Q)) := by
  rcases P.eq_empty_or_nonempty with rfl | hPn
  · exact ⟨S, le_rfl, Nat.le_self_pow two_ne_zero _, Or.inl fun _ _ _ _ _ => disjoint_empty _⟩
  let r (x y : V) := f x < f y ∧ x ∈ convexHull ℝ (insert y P)
  have of_between {x y z : V} (hy : y ∈ S) (hz : z ∈ P) (hne : x ≠ y) (h : Wbtw ℝ y x z) :
      r x y := by
    refine ⟨?_, (convex_convexHull ℝ _).mem_of_wbtw h (subset_convexHull ℝ _ (Set.mem_insert _ _))
      (subset_convexHull ℝ _ (Set.mem_insert_of_mem _ hz))⟩
    obtain ⟨t, ⟨ht0, -⟩, rfl⟩ := h
    rcases ht0.eq_or_lt with rfl | ht
    · simp at hne
    · rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module', smul_eq_mul]
      nlinarith [mul_pos ht (show 0 < f y - f z by linarith [hP z hz, hS y hy])]
  obtain ⟨T, hTS, hcard, hchain | hanti⟩ := exists_chain_or_antichain_square S r
    (fun x _ hx => (lt_irrefl (f x)) hx.1) fun _ _ _ _ _ _ hxy hyz =>
      ⟨hxy.1.trans hyz.1, convexHull_min (Set.insert_subset_iff.2 ⟨hyz.2,
        (Set.subset_insert _ _).trans (subset_convexHull ℝ _)⟩) (convex_convexHull ℝ _) hxy.2⟩
  · refine ⟨T, hTS, hcard, Or.inr fun x hx y hy hne => disjoint_left.2 fun d hd hdQ => ?_⟩
    rcases hchain hx hy hne with ⟨-, h⟩ | ⟨-, h⟩ <;>
      rw [convexHull_insert hPn, hPc.convexHull_eq] at h <;>
      obtain ⟨_, h1, u, hu, hseg⟩ := mem_convexJoin.1 h <;>
      rw [Set.mem_singleton_iff.1 h1] at hseg
    · have hul := (mem_segment_iff_wbtw.1 hseg).right_mem_affineSpan_of_left_ne hne.symm
      rw [Set.pair_comm y x] at hul
      exact hsep x (hTS hx) y u hu d hdQ hul hd
    · exact hsep x (hTS hx) y u hu d hdQ
        ((mem_segment_iff_wbtw.1 hseg).right_mem_affineSpan_of_left_ne hne) hd
  · refine ⟨T, hTS, hcard, Or.inl fun x hx y hy hne => disjoint_left.2 fun u hu huP => ?_⟩
    rcases (collinear_triple_of_mem_affineSpan_pair (left_mem_affineSpan_pair ℝ x y)
      (right_mem_affineSpan_pair ℝ x y) hu).wbtw_or_wbtw_or_wbtw with h | h | h
    · exact hanti hy hx hne.symm (of_between (hTS hx) huP hne.symm h)
    · exact (hP u huP).not_gt ((convex_Ioi (0 : ℝ)).mem_of_wbtw (h.map f) (hS y (hTS hy)) (hS x (hTS hx)))
    · exact hanti hx hy hne (of_between (hTS hy) huP hne h.symm)

end OMA.Erdos651ClusterOrder

theorem OMA.solution : OMA.R_Erdos651_erdos_651_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro S f₀ f₁ f₂ ε hε hS
  refine OMA.Erdos651ClusterOrder.select_middle_cluster S _ _ f₀
    (((convex_Iic 0).affine_preimage f₀).inter (((convex_Ici ε).affine_preimage f₁).inter
      ((convex_Ici ε).affine_preimage f₂))) (fun x hx => (hS x hx).1) (fun _ hz => hz.1)
    fun x hx y u hu d hd hul hdl => ?_
  obtain ⟨h0, h1, h2⟩ := hS x hx
  rcases (collinear_triple_of_mem_affineSpan_pair hul hdl
    (left_mem_affineSpan_pair ℝ x y)).wbtw_or_wbtw_or_wbtw with h | h | h
  · linarith [hd.2.2, show 0 < f₂ d from (convex_Ioi 0).mem_of_wbtw (h.map f₂) (hε.trans_le hu.2.2) h2]
  · linarith [show f₀ x ≤ 0 from (convex_Iic 0).mem_of_wbtw (h.map f₀) hd.1 hu.1]
  · linarith [hu.2.1, show f₁ u < 0 from (convex_Iio 0).mem_of_wbtw (h.map f₁) h1 (hd.2.1.trans_lt (by linarith))]
