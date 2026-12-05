import OMAReductions.R_Erdos101_erdos_101_R4_H2_R5

-- Reduction Erdos101.erdos_101.R4.H2.R5.H2.R1 of step Erdos101.erdos_101.R4.H2.R5.H2
-- Credit: @TheBarLab

/-!
# Rainbow `K_{2,2}` Heavy-Fibre Extraction, Two-Center Common-Neighbor Pencil, and Projective Grid-Chart Reduction (`R4.H2.R5.H2.R1`)

We reduce `OMA.R_Erdos101_erdos_101_R4_H2_R5.H2` by proving unconditionally:

1. **Exact rainbow `K_{2,2}` fibre inclusion (`k22_fibre_subset_common_offDiag`)**:
   For any pair `uu = (u0, u1) ∈ V0.offDiag`, every ordered butterfly completion `vv = (v0, v1) ∈ V1.offDiag`
   with `(uu, vv) ∈ K` lies in `N(u0, u1).offDiag`, where
   `N(u0, u1) = {v ∈ V1 | line[ℝ, u0, v] ∈ A ∧ line[ℝ, u1, v] ∈ A}`. Hence
   `|K(uu)| ≤ |N(u0, u1)| * (|N(u0, u1)| - 1) ≤ |N(u0, u1)|²`.
2. **Exact fibre summation and heavy two-center extraction (`exists_heavy_two_centers_of_k22`)**:
   Since `|K| = ∑ uu ∈ V0.offDiag, |K(uu)| ≥ (η⁴ / 8) * |V|⁴` and `|V0.offDiag| ≤ |V|²`,
   pigeonhole produces distinct centers `u0, u1 ∈ V0 ⊆ V` whose common `A`-neighbor set
   `T = N(u0, u1) ⊆ V1 ⊆ V` satisfies `(η² / 3) * |V| ≤ |T|`.
3. **Rainbow pencil distinctness (`common_neighbor_lines_ne`)**:
   Every `v ∈ T` satisfies `v ≠ u0`, `v ≠ u1`, `line[ℝ, u0, v] ∈ linesWithPointsFor 4 V`,
   `line[ℝ, u1, v] ∈ linesWithPointsFor 4 V`, and `line[ℝ, u0, v] ≠ line[ℝ, u1, v]`
   (since each rainbow line in `A` contains a unique point of `V0`).

This splits `OMA.R_Erdos101_erdos_101_R4_H2_R5.H2` cleanly into:
- `H1`: Projective-to-affine two-center chart theorem sending `(u0, u1)` to infinity along the
  horizontal and vertical directions;
- `H2`: Core affine 3-row/3-column grid-core sparsity: no sufficiently large five-free affine set
  `P ⊆ ℝ × ℝ` with vertical/horizontal cap `≤ 3` and a linear 3-row/3-column grid core `T' ⊆ P`
  spans quadratically many four-point non-vertical affine lines.
-/

namespace OMA.R_Erdos101_erdos_101_R4_H2_R5_H2_R1

open EuclideanGeometry
open scoped Classical BigOperators Finset

/-- Projective-to-affine two-center chart theorem: sending distinct centers `u, v ∈ S` to infinity
along the horizontal and vertical directions maps `S \ line[u, v]` to an affine configuration
`(P, T', L)` with vertical/horizontal cap `≤ 3`, affine-line cap `≤ 4`, 3-row/3-column grid core
`T' ⊆ P`, and `|L₄(S)| ≤ |L| + 4 * |S|`. -/
def H1 : Prop :=
  ∀ S T : Finset ℝ², ∀ u v : ℝ²,
    NonCollinearFor 5 (S : Set ℝ²) →
    u ∈ S → v ∈ S → u ≠ v → T ⊆ S →
    (∀ x ∈ T, x ≠ u ∧ x ≠ v ∧
      line[ℝ, u, x] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, v, x] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, u, x] ≠ line[ℝ, v, x]) →
    ∃ P T' L : Finset (ℝ × ℝ),
      P.card ≤ S.card ∧
      S.card ≤ P.card + 4 ∧
      T' ⊆ P ∧
      T.card ≤ T'.card + 4 ∧
      (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤ L.card + 4 * S.card ∧
      (∀ a : ℝ, (P.filter (fun p => p.1 = a)).card ≤ 3) ∧
      (∀ b : ℝ, (P.filter (fun p => p.2 = b)).card ≤ 3) ∧
      (∀ l : ℝ × ℝ, (P.filter (fun p => p.2 = l.1 * p.1 + l.2)).card ≤ 4) ∧
      (∀ l ∈ L, (P.filter (fun p => p.2 = l.1 * p.1 + l.2)).card = 4) ∧
      (∀ p ∈ T',
        (P.filter (fun q => q.1 = p.1)).card = 3 ∧
        (P.filter (fun q => q.2 = p.2)).card = 3)

/-- Core: subquadratic sparsity of four-point non-vertical affine lines on five-free planar sets
with vertical/horizontal cap `≤ 3` and a linear 3-row/3-column grid core `T' ⊆ P`. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ N : ℕ,
    ∀ P T' L : Finset (ℝ × ℝ),
      N ≤ P.card → T' ⊆ P →
      η * (P.card : ℝ) ≤ (T'.card : ℝ) →
      (∀ a : ℝ, (P.filter (fun p => p.1 = a)).card ≤ 3) →
      (∀ b : ℝ, (P.filter (fun p => p.2 = b)).card ≤ 3) →
      (∀ l : ℝ × ℝ, (P.filter (fun p => p.2 = l.1 * p.1 + l.2)).card ≤ 4) →
      (∀ l ∈ L, (P.filter (fun p => p.2 = l.1 * p.1 + l.2)).card = 4) →
      (∀ p ∈ T',
        (P.filter (fun q => q.1 = p.1)).card = 3 ∧
        (P.filter (fun q => q.2 = p.2)).card = 3) →
      (L.card : ℝ) < η * (P.card : ℝ) ^ 2

lemma four_lines_finite (V : Finset ℝ²) : (linesWithPointsFor 4 (V : Set ℝ²)).Finite := by
  refine ((V.offDiag.image (fun pq => line[ℝ, pq.1, pq.2])).finite_toSet).subset ?_
  rintro L ⟨⟨p, hp, q, hq, hpq, rfl⟩, _⟩
  exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(p, q), Finset.mem_offDiag.mpr ⟨hp, hq, hpq⟩, rfl⟩)

lemma card_A_le_four_lines_ncard {V : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (hA4 : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (V : Set ℝ²)) :
    A.card ≤ (linesWithPointsFor 4 (V : Set ℝ²)).ncard := by
  have hsub : (A : Set (AffineSubspace ℝ ℝ²)) ⊆ linesWithPointsFor 4 (V : Set ℝ²) :=
    fun L hL => hA4 L (Finset.mem_coe.mp hL)
  rw [← Set.ncard_coe_finset A]
  exact Set.ncard_le_ncard hsub (four_lines_finite V)

lemma k22_fibre_subset_common_offDiag
    {V0 V1 : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    {K : Finset ((ℝ² × ℝ²) × (ℝ² × ℝ²))}
    (_hKsub : K ⊆ V0.offDiag ×ˢ V1.offDiag)
    (hKprop : ∀ pq ∈ K,
      line[ℝ, pq.1.1, pq.2.1] ∈ A ∧ line[ℝ, pq.1.1, pq.2.2] ∈ A ∧
      line[ℝ, pq.1.2, pq.2.1] ∈ A ∧ line[ℝ, pq.1.2, pq.2.2] ∈ A)
    (uu : ℝ² × ℝ²) :
    V1.offDiag.filter (fun vv => (uu, vv) ∈ K) ⊆
      (V1.filter (fun v => line[ℝ, uu.1, v] ∈ A ∧ line[ℝ, uu.2, v] ∈ A)).offDiag := by
  intro vv hvv
  obtain ⟨hvv_od, hmem⟩ := Finset.mem_filter.mp hvv
  obtain ⟨hv0, hv1, hvne⟩ := Finset.mem_offDiag.mp hvv_od
  obtain ⟨h1, h2, h3, h4⟩ := hKprop (uu, vv) hmem
  exact Finset.mem_offDiag.mpr
    ⟨Finset.mem_filter.mpr ⟨hv0, h1, h3⟩, Finset.mem_filter.mpr ⟨hv1, h2, h4⟩, hvne⟩

lemma common_neighbor_lines_ne
    {V0 V1 : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (hV01 : Disjoint V0 V1)
    (hV0_one : ∀ L ∈ A, (V0.filter (fun p => p ∈ L)).card = 1)
    {u0 u1 v : ℝ²} (hu0 : u0 ∈ V0) (hu1 : u1 ∈ V0) (hu01 : u0 ≠ u1)
    (hv : v ∈ V1) (hL0 : line[ℝ, u0, v] ∈ A) (_hL1 : line[ℝ, u1, v] ∈ A) :
    v ≠ u0 ∧ v ≠ u1 ∧ line[ℝ, u0, v] ≠ line[ℝ, u1, v] := by
  refine ⟨fun h => Finset.disjoint_left.mp hV01 hu0 (h ▸ hv),
    fun h => Finset.disjoint_left.mp hV01 hu1 (h ▸ hv), ?_⟩
  intro heq
  have hm0 : u0 ∈ V0.filter (fun p => p ∈ line[ℝ, u0, v]) :=
    Finset.mem_filter.mpr ⟨hu0, left_mem_affineSpan_pair ℝ u0 v⟩
  have hm1 : u1 ∈ V0.filter (fun p => p ∈ line[ℝ, u0, v]) :=
    Finset.mem_filter.mpr ⟨hu1, heq.symm ▸ left_mem_affineSpan_pair ℝ u1 v⟩
  exact hu01 (Finset.card_le_one.mp (hV0_one _ hL0).le _ hm0 _ hm1)

theorem exists_heavy_two_centers_of_k22
    {η : ℝ} (hη : 0 < η)
    {V V0 V1 : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    {K : Finset ((ℝ² × ℝ²) × (ℝ² × ℝ²))}
    (hVpos : 0 < V.card)
    (hV0 : V0 ⊆ V) (hV1 : V1 ⊆ V)
    (hKsub : K ⊆ V0.offDiag ×ˢ V1.offDiag)
    (hKcard : (η ^ 4 / 8) * (V.card : ℝ) ^ 4 ≤ (K.card : ℝ))
    (hKprop : ∀ pq ∈ K,
      line[ℝ, pq.1.1, pq.2.1] ∈ A ∧ line[ℝ, pq.1.1, pq.2.2] ∈ A ∧
      line[ℝ, pq.1.2, pq.2.1] ∈ A ∧ line[ℝ, pq.1.2, pq.2.2] ∈ A) :
    ∃ u0 ∈ V0, ∃ u1 ∈ V0, u0 ≠ u1 ∧
      (η ^ 2 / 3) * (V.card : ℝ) ≤
        ((V1.filter (fun v => line[ℝ, u0, v] ∈ A ∧ line[ℝ, u1, v] ∈ A)).card : ℝ) := by
  have hsum_K : K.card = ∑ uu ∈ V0.offDiag, (V1.offDiag.filter (fun vv => (uu, vv) ∈ K)).card := by
    have hKeq : K = V0.offDiag.biUnion (fun uu => (V1.offDiag.filter (fun vv => (uu, vv) ∈ K)).map
        ⟨fun vv => (uu, vv), fun _ _ h => (Prod.mk.inj h).2⟩) := by
      ext ⟨uu, vv⟩
      simp only [Finset.mem_biUnion, Finset.mem_map, Function.Embedding.coeFn_mk, Finset.mem_filter]
      constructor
      · intro h
        have hm := Finset.mem_product.mp (hKsub h)
        exact ⟨uu, hm.1, vv, ⟨hm.2, h⟩, rfl⟩
      · rintro ⟨_, _, _, ⟨_, h⟩, heq⟩
        exact heq ▸ h
    nth_rw 1 [hKeq]
    rw [Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun _ _ => Finset.card_map _
    · intro u1 _ u2 _ hne
      refine Finset.disjoint_left.mpr fun x h1 h2 => ?_
      obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp h1
      obtain ⟨_, _, heq⟩ := Finset.mem_map.mp h2
      exact hne (Prod.mk.inj heq).1.symm
  have hV0od_ne : V0.offDiag.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hsum_K
    rw [hsum_K, Nat.cast_zero] at hKcard
    have hV_pos : (0 : ℝ) < (V.card : ℝ) := Nat.cast_pos.mpr hVpos
    have hpos : (0 : ℝ) < (η ^ 4 / 8) * (V.card : ℝ) ^ 4 := by positivity
    linarith
  have hV0od_le : (V0.offDiag.card : ℝ) ≤ (V.card : ℝ) ^ 2 := by
    have h1 : V0.offDiag.card ≤ V0.card * V0.card := by
      rw [Finset.offDiag_card]; exact Nat.sub_le _ _
    have h2 : V0.card ≤ V.card := Finset.card_le_card hV0
    have h3 : V0.offDiag.card ≤ V.card * V.card := h1.trans (Nat.mul_le_mul h2 h2)
    have h4 : (V0.offDiag.card : ℝ) ≤ ((V.card * V.card : ℕ) : ℝ) := Nat.cast_le.mpr h3
    simpa [sq] using h4
  have hex_uu : ∃ uu ∈ V0.offDiag,
      (η ^ 4 / 8) * (V.card : ℝ) ^ 2 ≤ ((V1.offDiag.filter (fun vv => (uu, vv) ∈ K)).card : ℝ) := by
    by_contra hall
    push Not at hall
    have hlt := Finset.sum_lt_sum_of_nonempty hV0od_ne hall
    rw [Finset.sum_const, nsmul_eq_mul, ← Nat.cast_sum, ← hsum_K] at hlt
    have hmul : (V0.offDiag.card : ℝ) * ((η ^ 4 / 8) * (V.card : ℝ) ^ 2) ≤
        (V.card : ℝ) ^ 2 * ((η ^ 4 / 8) * (V.card : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_right hV0od_le (by positivity)
    linarith
  obtain ⟨⟨u0, u1⟩, huu_mem, huu_ge⟩ := hex_uu
  obtain ⟨hu0, hu1, hu01⟩ := Finset.mem_offDiag.mp huu_mem
  refine ⟨u0, hu0, u1, hu1, hu01, ?_⟩
  let N := V1.filter (fun v => line[ℝ, u0, v] ∈ A ∧ line[ℝ, u1, v] ∈ A)
  have hfib_le : (V1.offDiag.filter (fun vv => ((u0, u1), vv) ∈ K)).card ≤ N.card * N.card := by
    calc (V1.offDiag.filter (fun vv => ((u0, u1), vv) ∈ K)).card
        ≤ N.offDiag.card := Finset.card_le_card (k22_fibre_subset_common_offDiag hKsub hKprop (u0, u1))
      _ ≤ N.card * N.card := by rw [Finset.offDiag_card]; exact Nat.sub_le _ _
  have hfib_real : ((V1.offDiag.filter (fun vv => ((u0, u1), vv) ∈ K)).card : ℝ) ≤ (N.card : ℝ) ^ 2 := by
    have h := Nat.cast_le (α := ℝ).mpr hfib_le
    simpa [sq] using h
  have hsq : ((η ^ 2 / 3) * (V.card : ℝ)) ^ 2 ≤ (N.card : ℝ) ^ 2 := by
    have h98 : (η ^ 2 / 3) ^ 2 ≤ η ^ 4 / 8 := by
      have : (η ^ 4 / 8) - (η ^ 2 / 3) ^ 2 = η ^ 4 / 72 := by ring
      have : (0 : ℝ) ≤ η ^ 4 / 72 := by positivity
      linarith
    have hV2 : (0 : ℝ) ≤ (V.card : ℝ) ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_right h98 hV2
    have hsq_eq : ((η ^ 2 / 3) * (V.card : ℝ)) ^ 2 = (η ^ 2 / 3) ^ 2 * (V.card : ℝ) ^ 2 := by ring
    linarith
  nlinarith [Nat.cast_nonneg (α := ℝ) N.card, Nat.cast_nonneg (α := ℝ) V.card]

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R4_H2_R5.H2 := by
  intro hchart hcore η hη _
  let η' : ℝ := min (η / 2) (η ^ 2 / 6)
  have hη' : 0 < η' := lt_min (by positivity) (by positivity)
  have hη'_1 : η' ≤ η / 2 := min_le_left _ _
  have hη'_2 : η' ≤ η ^ 2 / 6 := min_le_right _ _
  obtain ⟨N0, hN0⟩ := hcore η' hη'
  refine ⟨max (N0 + 4) (max (Nat.ceil (8 / η) + 5) (Nat.ceil (24 / η ^ 2) + 5)), ?_⟩
  intro V V0 V1 V2 V3 A K hVcard hNC hV0 hV1 _ _ h01 _ _ _ _ _ _ _ _ _ _ _ _ _ hA _ hKsub hKcard hKprop _
  by_contra hge
  push Not at hge
  have hVpos : 0 < V.card := by omega
  have hV_pos : (0 : ℝ) < (V.card : ℝ) := Nat.cast_pos.mpr hVpos
  have h8_le : 8 / η ≤ (V.card : ℝ) := by
    have h1 : 8 / η ≤ (Nat.ceil (8 / η) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (8 / η) : ℝ) ≤ (V.card : ℝ) := by exact_mod_cast (by omega : Nat.ceil (8 / η) ≤ V.card)
    exact h1.trans h2
  have h4V_le : 4 * (V.card : ℝ) ≤ (η / 2) * (V.card : ℝ) ^ 2 := by
    have h8 : 8 ≤ η * (V.card : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left h8_le hη.le
      rwa [mul_div_cancel₀ _ hη.ne'] at hm
    nlinarith
  have h24_le : 24 / η ^ 2 ≤ (V.card : ℝ) := by
    have h1 : 24 / η ^ 2 ≤ (Nat.ceil (24 / η ^ 2) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (24 / η ^ 2) : ℝ) ≤ (V.card : ℝ) := by
      exact_mod_cast (by omega : Nat.ceil (24 / η ^ 2) ≤ V.card)
    exact h1.trans h2
  have h4_le_eta2 : (4 : ℝ) ≤ (η ^ 2 / 6) * (V.card : ℝ) := by
    have h24 : 24 ≤ η ^ 2 * (V.card : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left h24_le (by positivity : (0 : ℝ) ≤ η ^ 2)
      rwa [mul_div_cancel₀ _ (by positivity)] at hm
    linarith
  obtain ⟨u0, hu0, u1, hu1, hu01, hTcard⟩ :=
    exists_heavy_two_centers_of_k22 hη hVpos hV0 hV1 hKsub hKcard
      (fun pq hpq => ⟨(hKprop pq hpq).1, (hKprop pq hpq).2.1, (hKprop pq hpq).2.2.1, (hKprop pq hpq).2.2.2.1⟩)
  let T := V1.filter (fun v => line[ℝ, u0, v] ∈ A ∧ line[ℝ, u1, v] ∈ A)
  have hTS : T ⊆ V := (Finset.filter_subset _ _).trans hV1
  have hTprop : ∀ x ∈ T, x ≠ u0 ∧ x ≠ u1 ∧
      line[ℝ, u0, x] ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
      line[ℝ, u1, x] ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
      line[ℝ, u0, x] ≠ line[ℝ, u1, x] := by
    intro x hx
    obtain ⟨hxV1, hL0, hL1⟩ := Finset.mem_filter.mp hx
    obtain ⟨hne0, hne1, hLne⟩ :=
      common_neighbor_lines_ne h01 (fun L hL => (hA L hL).2.1) hu0 hu1 hu01 hxV1 hL0 hL1
    exact ⟨hne0, hne1, (hA _ hL0).1, (hA _ hL1).1, hLne⟩
  obtain ⟨P, T', L, hPleV, hVleP4, hT'sub, hTleT'4, hL4le, hcol3, hrow3, haff4, hL4, hT'grid⟩ :=
    hchart V T u0 u1 hNC (hV0 hu0) (hV0 hu1) hu01 hTS hTprop
  have hPN0 : N0 ≤ P.card := by omega
  have hP_le_V_real : (P.card : ℝ) ≤ (V.card : ℝ) := Nat.cast_le.mpr hPleV
  have hT'_ge : η' * (P.card : ℝ) ≤ (T'.card : ℝ) := by
    have hT4_real : (T.card : ℝ) ≤ (T'.card : ℝ) + 4 := by exact_mod_cast hTleT'4
    have h1 : (η ^ 2 / 6) * (V.card : ℝ) ≤ (T'.card : ℝ) := by linarith
    have h2 : η' * (P.card : ℝ) ≤ (η ^ 2 / 6) * (V.card : ℝ) :=
      mul_le_mul hη'_2 hP_le_V_real (Nat.cast_nonneg _) (by positivity)
    exact h2.trans h1
  have hL_ge : η' * (P.card : ℝ) ^ 2 ≤ (L.card : ℝ) := by
    have hAL4 : (A.card : ℝ) ≤ ((linesWithPointsFor 4 (V : Set ℝ²)).ncard : ℝ) :=
      Nat.cast_le.mpr (card_A_le_four_lines_ncard (fun L hL => (hA L hL).1))
    have hL4_real : ((linesWithPointsFor 4 (V : Set ℝ²)).ncard : ℝ) ≤ (L.card : ℝ) + 4 * (V.card : ℝ) := by
      exact_mod_cast hL4le
    have h1 : (η / 2) * (V.card : ℝ) ^ 2 ≤ (L.card : ℝ) := by linarith
    have hP2_le : (P.card : ℝ) ^ 2 ≤ (V.card : ℝ) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) P.card]
    have h2 : η' * (P.card : ℝ) ^ 2 ≤ (η / 2) * (V.card : ℝ) ^ 2 :=
      mul_le_mul hη'_1 hP2_le (by positivity) (by positivity)
    exact h2.trans h1
  have hlt := hN0 P T' L hPN0 hT'sub hT'_ge hcol3 hrow3 haff4 hL4 hT'grid
  linarith

end OMA.R_Erdos101_erdos_101_R4_H2_R5_H2_R1
