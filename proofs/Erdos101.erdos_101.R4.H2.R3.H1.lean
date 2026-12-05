import OMAReductions.R_Erdos101_erdos_101_R4_H2_R3

/-!
# Strict x-order extraction on rainbow four-partite line families (`Erdos101.R4.H2.R3.H1`)

At most `|V| / 4` lines in `A` are vertical (having two distinct points of `V` with equal
first coordinate), since distinct vertical four-point lines are disjoint on `V`.
For `|V| ≥ ⌈1 / (2 * η)⌉ + 1`, at least `(η / 2) * |V|^2` lines in `A` are non-vertical,
so the four points on each line have pairwise distinct first coordinates. Sorting those
four coordinates assigns each non-vertical line to one of the `24` permutations of
`(V0, V1, V2, V3)`. Pigeonhole yields a permutation capturing at least `(η / 48) * |V|^2`
strictly x-ordered lines.
-/

namespace OMA.E101_R4_H2_R3_H1

open EuclideanGeometry Finset
open scoped Classical

private lemma eq_of_vertical_mem {L₁ L₂ : AffineSubspace ℝ ℝ²}
    {p₁ q₁ p₂ q₂ r : ℝ²}
    (hL₁ : L₁ = line[ℝ, p₁, q₁]) (hL₂ : L₂ = line[ℝ, p₂, q₂])
    (hne₁ : p₁ ≠ q₁) (hvx₁ : p₁ 0 = q₁ 0)
    (hne₂ : p₂ ≠ q₂) (hvx₂ : p₂ 0 = q₂ 0)
    (hr₁ : r ∈ L₁) (hr₂ : r ∈ L₂) : L₁ = L₂ := by
  have hchar : ∀ (L : AffineSubspace ℝ ℝ²) (p q : ℝ²),
      L = line[ℝ, p, q] → p ≠ q → p 0 = q 0 →
      ∀ x : ℝ², x ∈ L ↔ x 0 = p 0 := by
    intro L p q hL hne hvx x
    rw [hL, mem_affineSpan_pair_iff_exists_lineMap_eq]
    constructor
    · rintro ⟨t, rfl⟩
      simp [AffineMap.lineMap_apply_module, hvx]
      ring
    · intro hx0
      have hy : q 1 - p 1 ≠ 0 := by
        intro h
        apply hne
        ext i; fin_cases i
        · exact hvx
        · exact (sub_eq_zero.mp h).symm
      refine ⟨(x 1 - p 1) / (q 1 - p 1), ?_⟩
      ext i; fin_cases i
      · simp [AffineMap.lineMap_apply_module, hvx, hx0]; ring
      · simp [AffineMap.lineMap_apply_module]; field_simp [hy]; ring
  have hc₁ := hchar L₁ p₁ q₁ hL₁ hne₁ hvx₁
  have hc₂ := hchar L₂ p₂ q₂ hL₂ hne₂ hvx₂
  have h1 : r 0 = p₁ 0 := (hc₁ r).mp hr₁
  have h2 : r 0 = p₂ 0 := (hc₂ r).mp hr₂
  apply SetLike.ext
  intro x
  rw [hc₁, hc₂, ← h1, ← h2]

private lemma card_vertical_four_lines_le {S : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    4 * (A.filter (fun L => ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 = q 0)).card ≤
      S.card := by
  let V := A.filter (fun L => ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 = q 0)
  let pts : AffineSubspace ℝ ℝ² → Finset ℝ² := fun L => S.filter (fun p => p ∈ L)
  have hcard4 : ∀ L ∈ V, (pts L).card = 4 := by
    intro L hL
    have hL4 := hA L (Finset.mem_filter.mp hL).1
    have heq : ((pts L : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ (S : Set ℝ²) := by
      ext p; simp [pts, and_comm]
    rw [← Set.ncard_coe_finset, heq]
    exact hL4.2
  have hdisj : (V : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint pts := by
    intro L₁ hL₁ L₂ hL₂ hne
    change Disjoint (pts L₁) (pts L₂)
    rw [Finset.disjoint_left]
    intro r hr₁ hr₂
    apply hne
    obtain ⟨hA₁, p₁, _, q₁, _, hp₁, hq₁, hne₁, hvx₁⟩ := Finset.mem_filter.mp hL₁
    obtain ⟨hA₂, p₂, _, q₂, _, hp₂, hq₂, hne₂, hvx₂⟩ := Finset.mem_filter.mp hL₂
    obtain ⟨⟨a₁, _, b₁, _, _, hspan₁⟩, _⟩ := hA L₁ hA₁
    obtain ⟨⟨a₂, _, b₂, _, _, hspan₂⟩, _⟩ := hA L₂ hA₂
    have hL₁_eq : L₁ = line[ℝ, p₁, q₁] := by
      rw [← hspan₁] at hp₁ hq₁ ⊢
      exact (affineSpan_pair_eq_of_mem_of_mem_of_ne hp₁ hq₁ hne₁).symm
    have hL₂_eq : L₂ = line[ℝ, p₂, q₂] := by
      rw [← hspan₂] at hp₂ hq₂ ⊢
      exact (affineSpan_pair_eq_of_mem_of_mem_of_ne hp₂ hq₂ hne₂).symm
    exact eq_of_vertical_mem hL₁_eq hL₂_eq hne₁ hvx₁ hne₂ hvx₂
      (Finset.mem_filter.mp hr₁).2 (Finset.mem_filter.mp hr₂).2
  have hsub : V.biUnion pts ⊆ S := by
    intro p hp
    obtain ⟨L, _, hpL⟩ := Finset.mem_biUnion.mp hp
    exact (Finset.mem_filter.mp hpL).1
  calc
    4 * V.card = ∑ _L ∈ V, 4 := by simp [mul_comm]
    _ = ∑ L ∈ V, (pts L).card := Finset.sum_congr rfl (fun L hL => (hcard4 L hL).symm)
    _ = (V.biUnion pts).card := (Finset.card_biUnion hdisj).symm
    _ ≤ S.card := Finset.card_le_card hsub

private lemma exists_perm_strictMono (f : Fin 4 → ℝ) (hf : Function.Injective f) :
    ∃ σ : Equiv.Perm (Fin 4),
      f (σ 0) < f (σ 1) ∧ f (σ 1) < f (σ 2) ∧ f (σ 2) < f (σ 3) := by
  let S : Finset ℝ := Finset.univ.image f
  have hScard : S.card = 4 := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
  let e : Fin 4 ≃o S := S.orderIsoOfFin hScard
  have hmem : ∀ i : Fin 4, ∃ j : Fin 4, f j = (e i).1 := fun i => by
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (e i).2
    exact ⟨j, hj⟩
  let g : Fin 4 → Fin 4 := fun i => (hmem i).choose
  have hg_spec : ∀ i : Fin 4, f (g i) = (e i).1 := fun i => (hmem i).choose_spec
  have hg_inj : Function.Injective g := by
    intro i j hij
    have h1 : (e i).1 = (e j).1 := by rw [← hg_spec i, ← hg_spec j, hij]
    exact e.injective (Subtype.ext h1)
  let σ : Equiv.Perm (Fin 4) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
  refine ⟨σ, ?_, ?_, ?_⟩
  · change f (g 0) < f (g 1); rw [hg_spec 0, hg_spec 1]; exact e.strictMono (by decide)
  · change f (g 1) < f (g 2); rw [hg_spec 1, hg_spec 2]; exact e.strictMono (by decide)
  · change f (g 2) < f (g 3); rw [hg_spec 2, hg_spec 3]; exact e.strictMono (by decide)

theorem x_order_extraction : OMA.R_Erdos101_erdos_101_R4_H2_R3.H1 := by
  intro η hη
  refine ⟨Nat.ceil (1 / (2 * η)) + 1, ?_⟩
  intro V V0 V1 V2 V3 hN _ hV0 hV1 hV2 hV3 hd01 hd02 hd03 hd12 hd13 hd23 A hA hAcard
  let part : Fin 4 → Finset ℝ² := ![V0, V1, V2, V3]
  have hpart_sub : ∀ i : Fin 4, part i ⊆ V := by
    intro i; fin_cases i <;> assumption
  have hpart_disj : ∀ i j : Fin 4, i ≠ j → Disjoint (part i) (part j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [part, Disjoint.symm]
  let isVert : AffineSubspace ℝ ℝ² → Prop :=
    fun L => ∃ p ∈ V, ∃ q ∈ V, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 = q 0
  let A_vert := A.filter isVert
  let A_nv := A.filter (fun L => ¬ isVert L)
  have hV_le : 4 * A_vert.card ≤ V.card :=
    card_vertical_four_lines_le (fun L hL => (hA L hL).1)
  have hsplit : A_vert.card + A_nv.card = A.card :=
    Finset.card_filter_add_card_filter_not isVert
  have hAnv_ge : (η / 2) * (V.card : ℝ) ^ 2 ≤ (A_nv.card : ℝ) := by
    have hV_ge : 1 / (2 * η) ≤ (V.card : ℝ) := by
      have h1 : (Nat.ceil (1 / (2 * η)) : ℝ) ≤ (V.card : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil (1 / (2 * η)) ≤ V.card)
      exact (Nat.le_ceil _).trans h1
    have h1_le : (1 : ℝ) ≤ 2 * η * (V.card : ℝ) := by
      have hpos : (0 : ℝ) < 2 * η := by positivity
      have := (div_le_iff₀ hpos).mp hV_ge
      linarith
    have hV_leR : 4 * (A_vert.card : ℝ) ≤ (V.card : ℝ) := by exact_mod_cast hV_le
    have hspR : (A_vert.card : ℝ) + (A_nv.card : ℝ) = (A.card : ℝ) := by exact_mod_cast hsplit
    have hVnn : (0 : ℝ) ≤ (V.card : ℝ) := Nat.cast_nonneg _
    nlinarith
  let bucket : Equiv.Perm (Fin 4) → Finset (AffineSubspace ℝ ℝ²) := fun σ =>
    A_nv.filter (fun L =>
      ∀ p0 ∈ part (σ 0), ∀ p1 ∈ part (σ 1), ∀ p2 ∈ part (σ 2), ∀ p3 ∈ part (σ 3),
        p0 ∈ L → p1 ∈ L → p2 ∈ L → p3 ∈ L →
        p0 0 < p1 0 ∧ p1 0 < p2 0 ∧ p2 0 < p3 0)
  have hcover : A_nv ⊆ (Finset.univ : Finset (Equiv.Perm (Fin 4))).biUnion bucket := by
    intro L hL
    obtain ⟨hLA, hnv⟩ := Finset.mem_filter.mp hL
    obtain ⟨_, h0, h1, h2, h3⟩ := hA L hLA
    have hcard1 : ∀ i : Fin 4, ((part i).filter (fun p => p ∈ L)).card = 1 := by
      intro i; fin_cases i <;> assumption
    have hex_pt : ∀ i : Fin 4, ∃ p ∈ part i, p ∈ L := fun i => by
      obtain ⟨p, hp⟩ := Finset.card_eq_one.mp (hcard1 i)
      have hp' : p ∈ (part i).filter (fun q => q ∈ L) := by rw [hp]; simp
      exact ⟨p, (Finset.mem_filter.mp hp').1, (Finset.mem_filter.mp hp').2⟩
    let pt : Fin 4 → ℝ² := fun i => (hex_pt i).choose
    have hpt_part : ∀ i : Fin 4, pt i ∈ part i := fun i => (hex_pt i).choose_spec.1
    have hpt_L : ∀ i : Fin 4, pt i ∈ L := fun i => (hex_pt i).choose_spec.2
    have hpt_uniq : ∀ i : Fin 4, ∀ p ∈ part i, p ∈ L → p = pt i := by
      intro i p hp hpL
      obtain ⟨q, hq⟩ := Finset.card_eq_one.mp (hcard1 i)
      have hp1 : p ∈ ({q} : Finset ℝ²) := by rw [← hq]; exact Finset.mem_filter.mpr ⟨hp, hpL⟩
      have hp2 : pt i ∈ ({q} : Finset ℝ²) := by
        rw [← hq]; exact Finset.mem_filter.mpr ⟨hpt_part i, hpt_L i⟩
      exact (Finset.mem_singleton.mp hp1).trans (Finset.mem_singleton.mp hp2).symm
    have hx_inj : Function.Injective (fun i : Fin 4 => (pt i) 0) := by
      intro i j hij
      by_contra hne
      apply hnv
      have hpt_ne : pt i ≠ pt j := fun h =>
        Finset.disjoint_left.mp (hpart_disj i j hne) (hpt_part i) (h ▸ hpt_part j)
      exact ⟨pt i, hpart_sub i (hpt_part i), pt j, hpart_sub j (hpt_part j),
        hpt_L i, hpt_L j, hpt_ne, hij⟩
    obtain ⟨σ, hlt01, hlt12, hlt23⟩ := exists_perm_strictMono (fun i => (pt i) 0) hx_inj
    refine Finset.mem_biUnion.mpr ⟨σ, Finset.mem_univ σ, Finset.mem_filter.mpr ⟨hL, ?_⟩⟩
    intro p0 hp0 p1 hp1 p2 hp2 p3 hp3 hL0 hL1 hL2 hL3
    rw [hpt_uniq (σ 0) p0 hp0 hL0, hpt_uniq (σ 1) p1 hp1 hL1,
      hpt_uniq (σ 2) p2 hp2 hL2, hpt_uniq (σ 3) p3 hp3 hL3]
    exact ⟨hlt01, hlt12, hlt23⟩
  have huniv_ne : (Finset.univ : Finset (Equiv.Perm (Fin 4))).Nonempty :=
    ⟨Equiv.refl _, Finset.mem_univ _⟩
  obtain ⟨σ, _, hmax⟩ := Finset.exists_max_image Finset.univ (fun σ => (bucket σ).card) huniv_ne
  have hperm_card : (Finset.univ : Finset (Equiv.Perm (Fin 4))).card = 24 := by
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    decide
  have hAnv_le : A_nv.card ≤ 24 * (bucket σ).card := by
    calc
      A_nv.card ≤ ((Finset.univ : Finset (Equiv.Perm (Fin 4))).biUnion bucket).card :=
          Finset.card_le_card hcover
      _ ≤ ∑ τ : Equiv.Perm (Fin 4), (bucket τ).card := Finset.card_biUnion_le
      _ ≤ ∑ _τ : Equiv.Perm (Fin 4), (bucket σ).card :=
          Finset.sum_le_sum fun τ _ => hmax τ (Finset.mem_univ _)
      _ = 24 * (bucket σ).card := by rw [Finset.sum_const, smul_eq_mul, hperm_card]
  refine ⟨part (σ 0), part (σ 1), part (σ 2), part (σ 3),
    hpart_sub (σ 0), hpart_sub (σ 1), hpart_sub (σ 2), hpart_sub (σ 3),
    hpart_disj (σ 0) (σ 1) (by intro h; exact absurd (σ.injective h) (by decide)),
    hpart_disj (σ 0) (σ 2) (by intro h; exact absurd (σ.injective h) (by decide)),
    hpart_disj (σ 0) (σ 3) (by intro h; exact absurd (σ.injective h) (by decide)),
    hpart_disj (σ 1) (σ 2) (by intro h; exact absurd (σ.injective h) (by decide)),
    hpart_disj (σ 1) (σ 3) (by intro h; exact absurd (σ.injective h) (by decide)),
    hpart_disj (σ 2) (σ 3) (by intro h; exact absurd (σ.injective h) (by decide)),
    bucket σ, (Finset.filter_subset _ _).trans (Finset.filter_subset _ _), ?_, ?_⟩
  · have hleR : (A_nv.card : ℝ) ≤ 24 * ((bucket σ).card : ℝ) := by exact_mod_cast hAnv_le
    linarith
  · intro L hL
    obtain ⟨hLnv, hord⟩ := Finset.mem_filter.mp hL
    have hLA : L ∈ A := (Finset.mem_filter.mp hLnv).1
    obtain ⟨_, h0, h1, h2, h3⟩ := hA L hLA
    have hcard1 : ∀ i : Fin 4, ((part i).filter (fun p => p ∈ L)).card = 1 := by
      intro i; fin_cases i <;> assumption
    exact ⟨hcard1 (σ 0), hcard1 (σ 1), hcard1 (σ 2), hcard1 (σ 3), hord⟩

end OMA.E101_R4_H2_R3_H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R4_H2_R3.H1 :=
  OMA.E101_R4_H2_R3_H1.x_order_extraction
