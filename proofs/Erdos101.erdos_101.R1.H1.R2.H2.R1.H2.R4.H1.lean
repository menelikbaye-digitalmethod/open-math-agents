import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R4

-- Step Erdos101.erdos_101.R1.H1.R2.H2.R1.H2.R4.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H1.R2.H2.R1.H2.R4
-- Credit: @joffewilliam
-- Cut the points into K blocks by the number of points strictly to their left, drop the lines with two
-- marked points in one block, and pigeonhole the remaining lines by their block pattern.

open EuclideanGeometry Finset
open scoped Classical Affine

namespace OMA.ScoutBlocks

/-- A vertical line carries at most four points of `S`. -/
lemma vert_le (S : Finset ℝ²) (h5 : NonCollinearFor 5 (S : Set ℝ²)) (c : ℝ) :
    (S.filter fun q => q 0 = c).card ≤ 4 := by
  by_contra hc
  obtain ⟨U, hU, hU5⟩ := Finset.exists_subset_card_eq
    (show 5 ≤ (S.filter fun q => q 0 = c).card by omega)
  apply h5 (U : Set ℝ²) (Finset.coe_subset.mpr (hU.trans (Finset.filter_subset _ _)))
    U.finite_toSet (by simpa using hU5)
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨EuclideanSpace.single (0 : Fin 2) c, EuclideanSpace.single (1 : Fin 2) (1 : ℝ),
    fun p hp => ⟨p 1, ?_⟩⟩
  have h0 : p 0 = c := (Finset.mem_filter.1 (hU hp)).2
  ext i
  fin_cases i <;> simp [h0, vadd_eq_add]

/-- Number of points of `S` strictly to the left of `p`. -/
noncomputable def lft (S : Finset ℝ²) (p : ℝ²) : ℕ := (S.filter fun q => q 0 < p 0).card

/-- Block index of `p`. -/
noncomputable def blk (S : Finset ℝ²) (K : ℕ) (p : ℝ²) : ℕ := K * lft S p / S.card

lemma lft_mono (S : Finset ℝ²) {p q : ℝ²} (h : p 0 ≤ q 0) : lft S p ≤ lft S q := by
  apply Finset.card_le_card
  intro x hx
  rw [Finset.mem_filter] at hx ⊢
  exact ⟨hx.1, lt_of_lt_of_le hx.2 h⟩

lemma x_lt_of_blk_lt (S : Finset ℝ²) (K : ℕ) {p q : ℝ²} (h : blk S K p < blk S K q) :
    p 0 < q 0 := by
  by_contra hc
  have h1 : lft S q ≤ lft S p := lft_mono S (not_lt.1 hc)
  have h2 : blk S K q ≤ blk S K p := Nat.div_le_div_right (Nat.mul_le_mul_left _ h1)
  omega

lemma fibre_le (S : Finset ℝ²) (h5 : NonCollinearFor 5 (S : Set ℝ²)) (K : ℕ) (p : ℝ²)
    (hn : 0 < S.card) :
    K * (S.filter fun q => blk S K q = blk S K p).card ≤ S.card + K * 4 := by
  set F := S.filter fun q => blk S K q = blk S K p with hF
  rcases F.eq_empty_or_nonempty with h0 | hne
  · simp [h0]
  obtain ⟨m, hm, hmin⟩ := F.exists_min_image (fun q => q 0) hne
  obtain ⟨M, hM, hmax⟩ := F.exists_max_image (fun q => q 0) hne
  have hsub : F ⊆ ((S.filter fun q => q 0 < M 0) \ (S.filter fun q => q 0 < m 0))
      ∪ (S.filter fun q => q 0 = M 0) := by
    intro q hq
    have hqS : q ∈ S := (Finset.mem_filter.1 hq).1
    rcases lt_or_eq_of_le (hmax q hq) with h | h
    · refine Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨Finset.mem_filter.2 ⟨hqS, h⟩, ?_⟩)
      intro h'
      exact absurd (Finset.mem_filter.1 h').2 (not_lt.2 (hmin q hq))
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hqS, h⟩)
  have hmM : m 0 ≤ M 0 := hmax m hm
  have hss : (S.filter fun q => q 0 < m 0) ⊆ (S.filter fun q => q 0 < M 0) := by
    intro q hq
    rw [Finset.mem_filter] at hq ⊢
    exact ⟨hq.1, lt_of_lt_of_le hq.2 hmM⟩
  have hcard : F.card ≤ (lft S M - lft S m) + 4 := by
    refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
    rw [Finset.card_sdiff_of_subset hss]
    exact Nat.add_le_add_left (vert_le S h5 (M 0)) _
  have hbm : blk S K m = blk S K p := (Finset.mem_filter.1 hm).2
  have hbM : blk S K M = blk S K p := (Finset.mem_filter.1 hM).2
  have e1 : blk S K p * S.card ≤ K * lft S m := by
    rw [← hbm]
    exact Nat.div_mul_le_self _ _
  have e2 : K * lft S M < blk S K p * S.card + S.card := by
    rw [← hbM]
    exact Nat.lt_div_mul_add hn
  have e3 : K * (lft S M - lft S m) ≤ S.card := by
    rw [Nat.mul_sub]
    omega
  calc K * F.card ≤ K * ((lft S M - lft S m) + 4) := Nat.mul_le_mul_left _ hcard
    _ = K * (lft S M - lft S m) + K * 4 := Nat.mul_add _ _ _
    _ ≤ S.card + K * 4 := Nat.add_le_add_right e3 _

end OMA.ScoutBlocks

open OMA.ScoutBlocks in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R4.H1 := by
  intro η hη
  obtain ⟨K, hK⟩ := exists_nat_gt (4 / η)
  have hKpos : (0 : ℝ) < K := lt_trans (div_pos (by norm_num) hη) hK
  have hK0 : 0 < K := by exact_mod_cast hKpos
  have hηK : 4 < (K : ℝ) * η := (div_lt_iff₀ hη).1 hK
  have hK4 : (0 : ℝ) < 2 * (K : ℝ) ^ 4 := mul_pos two_pos (pow_pos hKpos 4)
  obtain ⟨N, hN⟩ := exists_nat_gt (16 / η)
  refine ⟨η / (2 * (K : ℝ) ^ 4), div_pos hη hK4, N, ?_⟩
  intro S B pt hNS h5 hB hline hinj hmem
  have hnR : 16 / η < (S.card : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hNS)
  have hnpos : (0 : ℝ) < S.card := lt_trans (div_pos (by norm_num) hη) hnR
  have hn : 0 < S.card := by exact_mod_cast hnpos
  have hηn : 16 < (S.card : ℝ) * η := (div_lt_iff₀ hη).1 hnR
  set P := (S ×ˢ S).filter (fun z => z.1 ≠ z.2 ∧ blk S K z.1 = blk S K z.2) with hP
  have hPcard : K * P.card ≤ S.card * (S.card + K * 4) := by
    have hsub : P ⊆ S.biUnion (fun p =>
        (S.filter fun q => blk S K q = blk S K p).image (fun q => (p, q))) := by
      intro z hz
      obtain ⟨hz1, _, hz3⟩ := Finset.mem_filter.1 hz
      obtain ⟨ha, hb⟩ := Finset.mem_product.1 hz1
      exact Finset.mem_biUnion.2 ⟨z.1, ha, Finset.mem_image.2
        ⟨z.2, Finset.mem_filter.2 ⟨hb, hz3.symm⟩, rfl⟩⟩
    have h1 : P.card ≤ ∑ p ∈ S, (S.filter fun q => blk S K q = blk S K p).card :=
      (Finset.card_le_card hsub).trans
        (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_image_le))
    calc K * P.card
        ≤ K * ∑ p ∈ S, (S.filter fun q => blk S K q = blk S K p).card := Nat.mul_le_mul_left _ h1
      _ = ∑ p ∈ S, K * (S.filter fun q => blk S K q = blk S K p).card := Finset.mul_sum _ _ _
      _ ≤ ∑ _p ∈ S, (S.card + K * 4) := Finset.sum_le_sum fun p _ => fibre_le S h5 K p hn
      _ = S.card * (S.card + K * 4) := by rw [Finset.sum_const, smul_eq_mul]
  have hPR : (P.card : ℝ) ≤ η / 2 * (S.card : ℝ) ^ 2 := by
    have h1 : (K : ℝ) * P.card ≤ (S.card : ℝ) * ((S.card : ℝ) + K * 4) := by
      exact_mod_cast hPcard
    have h2 : (S.card : ℝ) * S.card ≤ (S.card : ℝ) * S.card * ((K : ℝ) * η / 4) :=
      le_mul_of_one_le_right (mul_nonneg hnpos.le hnpos.le) (by linarith)
    have h3 : (K : ℝ) * S.card * 16 ≤ (K : ℝ) * S.card * ((S.card : ℝ) * η) :=
      mul_le_mul_of_nonneg_left hηn.le (mul_nonneg hKpos.le hnpos.le)
    have h4 : (K : ℝ) * P.card ≤ (K : ℝ) * (η / 2 * (S.card : ℝ) ^ 2) := by
      nlinarith [h1, h2, h3]
    exact le_of_mul_le_mul_left h4 hKpos
  set Bad := B.filter (fun L => ∃ i j, i ≠ j ∧ blk S K (pt L i) = blk S K (pt L j)) with hBad
  set G := B.filter (fun L => ¬ ∃ i j, i ≠ j ∧ blk S K (pt L i) = blk S K (pt L j)) with hG
  have hsplit : Bad.card + G.card = B.card := Finset.card_filter_add_card_filter_not _
  have hBadP : Bad.card ≤ P.card := by
    have hsub : Bad ⊆ P.image (fun z => line[ℝ, z.1, z.2]) := by
      intro L hL
      obtain ⟨hLB, i, j, hij, hb⟩ := Finset.mem_filter.1 hL
      have hne : pt L i ≠ pt L j := fun h => hij (hinj L hLB h)
      refine Finset.mem_image.2 ⟨(pt L i, pt L j), Finset.mem_filter.2
        ⟨Finset.mem_product.2 ⟨(hmem L hLB i).1, (hmem L hLB j).1⟩, hne, hb⟩, ?_⟩
      have hi := (hmem L hLB i).2
      have hj := (hmem L hLB j).2
      have h := hline L hLB
      dsimp only [linesWithPointsFor] at h
      obtain ⟨⟨a, _, b, _, _, hab⟩, _⟩ := h
      show line[ℝ, pt L i, pt L j] = L
      refine Eq.trans ?_ hab
      exact affineSpan_pair_eq_of_mem_of_mem_of_ne (by rw [hab]; exact hi) (by rw [hab]; exact hj) hne
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  have hGR : η / 2 * (S.card : ℝ) ^ 2 ≤ G.card := by
    have h1 : (Bad.card : ℝ) + G.card = B.card := by exact_mod_cast hsplit
    have h2 : (Bad.card : ℝ) ≤ P.card := by exact_mod_cast hBadP
    linarith
  have hmaps : ∀ L ∈ G, (fun i => blk S K (pt L i))
      ∈ Fintype.piFinset (fun _ : Fin 4 => Finset.range K) := by
    intro L hL
    have hLB := (Finset.mem_filter.1 hL).1
    refine Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 ?_
    have hlt : lft S (pt L i) < S.card := by
      show (S.filter fun q => q 0 < (pt L i) 0).card < S.card
      exact Finset.card_lt_card
        (Finset.filter_ssubset.2 ⟨pt L i, (hmem L hLB i).1, lt_irrefl _⟩)
    exact (Nat.div_lt_iff_lt_mul hn).2 (Nat.mul_lt_mul_of_pos_left hlt hK0)
  have hne : (Fintype.piFinset (fun _ : Fin 4 => Finset.range K)).Nonempty :=
    ⟨fun _ => 0, Fintype.mem_piFinset.2 fun _ => Finset.mem_range.2 hK0⟩
  have hcount : (Fintype.piFinset (fun _ : Fin 4 => Finset.range K)).card
      • (η / (2 * (K : ℝ) ^ 4) * (S.card : ℝ) ^ 2) ≤ (G.card : ℝ) := by
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_range, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hk : (K : ℝ) ≠ 0 := hKpos.ne'
    have e : ((K ^ 4 : ℕ) : ℝ) * (η / (2 * (K : ℝ) ^ 4) * (S.card : ℝ) ^ 2)
        = η / 2 * (S.card : ℝ) ^ 2 := by
      push_cast
      field_simp
    rw [e]
    exact hGR
  obtain ⟨y, _, hy⟩ :=
    Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to hmaps hne hcount
  set D := G.filter (fun L => (fun i => blk S K (pt L i)) = y) with hD
  have hDpos : (0 : ℝ) < D.card :=
    lt_of_lt_of_le (mul_pos (div_pos hη hK4) (pow_pos hnpos 2)) hy
  refine ⟨D, ?_, hy, ?_⟩
  · intro L hL
    exact (Finset.mem_filter.1 (Finset.mem_filter.1 hL).1).1
  intro i j hij
  obtain ⟨L0, hL0⟩ : D.Nonempty := Finset.card_pos.1 (by exact_mod_cast hDpos)
  have hval : ∀ L ∈ D, ∀ k, blk S K (pt L k) = y k :=
    fun L hL k => congrFun (Finset.mem_filter.1 hL).2 k
  have hyne : y i ≠ y j := by
    intro h
    have hG0 := (Finset.mem_filter.1 hL0).1
    exact (Finset.mem_filter.1 hG0).2 ⟨i, j, hij, by rw [hval L0 hL0 i, hval L0 hL0 j, h]⟩
  rcases lt_or_gt_of_ne hyne with h | h
  · left
    intro L hL M hM
    exact x_lt_of_blk_lt S K (by rw [hval L hL i, hval M hM j]; exact h)
  · right
    intro L hL M hM
    exact x_lt_of_blk_lt S K (by rw [hval L hL j, hval M hM i]; exact h)
