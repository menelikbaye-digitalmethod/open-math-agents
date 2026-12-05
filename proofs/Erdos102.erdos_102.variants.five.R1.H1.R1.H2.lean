import OMAReductions.R_Erdos102_erdos_102_variants_five_R1_H1_R1

/-!
# Proof of `Erdos102.erdos_102.variants.five.R1.H1.R1.H2`

Establishes the dense 4-rich core pruning lemma by choosing a minimum-cardinality
subset `Q ⊆ P` satisfying the linear potential inequality
`(richLineCount P : ℝ) ≤ richLineCount Q + (c / 2 * P.card) * (P.card - Q.card)`.
-/

open EuclideanGeometry
open scoped Classical

private lemma affineSpan_pair_eq_of_isLine {L : AffineSubspace ℝ ℝ²} (hL : IsLine L)
    {a b : ℝ²} (ha : a ∈ L) (hb : b ∈ L) (hab : a ≠ b) :
    affineSpan ℝ ({a, b} : Set ℝ²) = L := by
  have hle : affineSpan ℝ ({a, b} : Set ℝ²) ≤ L := by
    rw [affineSpan_le]
    rintro x (rfl | rfl)
    · exact ha
    · exact hb
  have hdir_le : (affineSpan ℝ ({a, b} : Set ℝ²)).direction ≤ L.direction :=
    AffineSubspace.direction_le hle
  have ha_span : a ∈ affineSpan ℝ ({a, b} : Set ℝ²) :=
    subset_affineSpan ℝ _ (by simp)
  have hb_span : b ∈ affineSpan ℝ ({a, b} : Set ℝ²) :=
    subset_affineSpan ℝ _ (by simp)
  have hv_mem : b -ᵥ a ∈ (affineSpan ℝ ({a, b} : Set ℝ²)).direction :=
    AffineSubspace.vsub_mem_direction hb_span ha_span
  have hv_ne : b -ᵥ a ≠ (0 : ℝ²) := vsub_ne_zero.mpr hab.symm
  have hspan_le : Submodule.span ℝ ({b -ᵥ a} : Set ℝ²) ≤
      (affineSpan ℝ ({a, b} : Set ℝ²)).direction :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr hv_mem
  have hfr : Module.finrank ℝ (Submodule.span ℝ ({b -ᵥ a} : Set ℝ²)) = 1 :=
    finrank_span_singleton hv_ne
  have hfin1 : 1 ≤ Module.finrank ℝ (affineSpan ℝ ({a, b} : Set ℝ²)).direction := by
    rw [← hfr]
    exact Submodule.finrank_mono hspan_le
  have hfinL : Module.finrank ℝ L.direction = 1 := hL
  have hfin_le : Module.finrank ℝ (affineSpan ℝ ({a, b} : Set ℝ²)).direction ≤ 1 := by
    rw [← hfinL]
    exact Submodule.finrank_mono hdir_le
  have hdir_eq : (affineSpan ℝ ({a, b} : Set ℝ²)).direction = L.direction :=
    Submodule.eq_of_le_of_finrank_eq hdir_le (by omega)
  refine le_antisymm hle ?_
  intro x hx
  have hxv : x -ᵥ a ∈ (affineSpan ℝ ({a, b} : Set ℝ²)).direction := by
    rw [hdir_eq]
    exact AffineSubspace.vsub_mem_direction hx ha
  have hmem := AffineSubspace.vadd_mem_of_mem_direction hxv ha_span
  rwa [vsub_vadd] at hmem

private lemma richLines_subset_image (S : Finset ℝ²) :
    {L : AffineSubspace ℝ ℝ² | IsLine L ∧ 3 < Erdos102.pointsOn S L} ⊆
      (((S ×ˢ S).image (fun p : ℝ² × ℝ² => affineSpan ℝ ({p.1, p.2} : Set ℝ²))) :
        Set (AffineSubspace ℝ ℝ²)) := by
  intro L ⟨hL, h3⟩
  have h1 : 1 < (S.filter (· ∈ L)).card := by
    unfold Erdos102.pointsOn at h3
    omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h1
  rw [Finset.mem_filter] at ha hb
  rw [Finset.mem_coe, Finset.mem_image]
  refine ⟨(a, b), Finset.mem_product.mpr ⟨ha.1, hb.1⟩, ?_⟩
  exact affineSpan_pair_eq_of_isLine hL ha.2 hb.2 hab

private lemma richLines_finite (S : Finset ℝ²) :
    {L : AffineSubspace ℝ ℝ² | IsLine L ∧ 3 < Erdos102.pointsOn S L}.Finite :=
  ((S ×ˢ S).image _).finite_toSet.subset (richLines_subset_image S)

private lemma richLineCount_le_sq (S : Finset ℝ²) :
    Erdos102.richLineCount S ≤ S.card ^ 2 := by
  unfold Erdos102.richLineCount
  have hle := Set.ncard_le_ncard (richLines_subset_image S) (((S ×ˢ S).image _).finite_toSet)
  rw [Set.ncard_coe_finset] at hle
  calc {L : AffineSubspace ℝ ℝ² | IsLine L ∧ 3 < Erdos102.pointsOn S L}.ncard
      ≤ ((S ×ˢ S).image (fun p : ℝ² × ℝ² => affineSpan ℝ ({p.1, p.2} : Set ℝ²))).card := hle
    _ ≤ (S ×ˢ S).card := Finset.card_image_le
    _ = S.card ^ 2 := by rw [Finset.card_product, sq]

private lemma richLineCount_le_erase_add_deg (Q : Finset ℝ²) (q : ℝ²) :
    Erdos102.richLineCount Q ≤
      Erdos102.richLineCount (Q.erase q) +
        {L : AffineSubspace ℝ ℝ² | IsLine L ∧ q ∈ L ∧ 3 < Erdos102.pointsOn Q L}.ncard := by
  unfold Erdos102.richLineCount
  let R := {L : AffineSubspace ℝ ℝ² | IsLine L ∧ 3 < Erdos102.pointsOn Q L}
  let R' := {L : AffineSubspace ℝ ℝ² | IsLine L ∧ 3 < Erdos102.pointsOn (Q.erase q) L}
  let D := {L : AffineSubspace ℝ ℝ² | IsLine L ∧ q ∈ L ∧ 3 < Erdos102.pointsOn Q L}
  have hsub : R ⊆ R' ∪ D := by
    intro L ⟨hL, h3⟩
    by_cases hqL : q ∈ L
    · exact Or.inr ⟨hL, hqL, h3⟩
    · refine Or.inl ⟨hL, ?_⟩
      have heq : (Q.erase q).filter (· ∈ L) = Q.filter (· ∈ L) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨⟨_, hxQ⟩, hxL⟩; exact ⟨hxQ, hxL⟩
        · rintro ⟨hxQ, hxL⟩
          exact ⟨⟨fun h => hqL (h ▸ hxL), hxQ⟩, hxL⟩
      unfold Erdos102.pointsOn at h3 ⊢
      rwa [heq]
  have hD_fin : D.Finite := (richLines_finite Q).subset fun L ⟨hL, _, h3⟩ => ⟨hL, h3⟩
  have hU_fin : (R' ∪ D).Finite := (richLines_finite (Q.erase q)).union hD_fin
  exact (Set.ncard_le_ncard hsub hU_fin).trans (Set.ncard_union_le R' D)

theorem OMA.solution : OMA.R_Erdos102_erdos_102_variants_five_R1_H1_R1.H2 := by
  intro c hc P hrich
  let n := P.card
  let Inv : Finset ℝ² → Prop := fun Q =>
    (Erdos102.richLineCount P : ℝ) ≤
      (Erdos102.richLineCount Q : ℝ) + (c / 2 * (n : ℝ)) * ((n - Q.card : ℕ) : ℝ)
  let Cands := P.powerset.filter Inv
  have hP_mem : P ∈ Cands := by
    simp only [Cands, Finset.mem_filter, Finset.mem_powerset, Inv]
    refine ⟨Finset.Subset.refl P, ?_⟩
    have hzero : n - P.card = 0 := Nat.sub_self P.card
    rw [hzero]
    simp
  obtain ⟨Q, hQ_mem, hQ_min⟩ := Finset.exists_min_image Cands Finset.card ⟨P, hP_mem⟩
  have hQ_sub : Q ⊆ P := Finset.mem_powerset.mp (Finset.mem_filter.mp hQ_mem).1
  have hQ_inv : Inv Q := (Finset.mem_filter.mp hQ_mem).2
  have hQ_le_n : Q.card ≤ n := Finset.card_le_card hQ_sub
  have hrich_Q : c / 2 * (P.card : ℝ) ^ 2 ≤ Erdos102.richLineCount Q := by
    have hsub_le : ((n - Q.card : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast Nat.sub_le n Q.card
    have hc2n : 0 ≤ c / 2 * (n : ℝ) := by positivity
    have hterm : (c / 2 * (n : ℝ)) * ((n - Q.card : ℕ) : ℝ) ≤ c / 2 * (n : ℝ) ^ 2 := by
      calc (c / 2 * (n : ℝ)) * ((n - Q.card : ℕ) : ℝ)
          ≤ (c / 2 * (n : ℝ)) * (n : ℝ) := mul_le_mul_of_nonneg_left hsub_le hc2n
        _ = c / 2 * (n : ℝ) ^ 2 := by ring
    dsimp only [Inv, n] at hQ_inv hterm
    linarith
  have hsize_Q : c / 2 * (P.card : ℝ) ^ 2 ≤ (Q.card : ℝ) ^ 2 := by
    have hsq : (Erdos102.richLineCount Q : ℝ) ≤ (Q.card : ℝ) ^ 2 := by
      exact_mod_cast richLineCount_le_sq Q
    exact hrich_Q.trans hsq
  refine ⟨Q, hQ_sub, hrich_Q, hsize_Q, ?_⟩
  intro q hqQ
  by_contra hlt
  have hlt' : ({L : AffineSubspace ℝ ℝ² | IsLine L ∧ q ∈ L ∧ 3 < Erdos102.pointsOn Q L}.ncard : ℝ) <
      c / 2 * (P.card : ℝ) := lt_of_not_ge hlt
  let Q' := Q.erase q
  have hQ'_sub : Q' ⊆ P := (Finset.erase_subset q Q).trans hQ_sub
  have hQ'_card : Q'.card + 1 = Q.card := Finset.card_erase_add_one hqQ
  have hQ'_diff : ((n - Q'.card : ℕ) : ℝ) = ((n - Q.card : ℕ) : ℝ) + 1 := by
    have hnat : n - Q'.card = (n - Q.card) + 1 := by omega
    rw [hnat]
    push_cast
    rfl
  have hstep : (Erdos102.richLineCount Q : ℝ) ≤
      (Erdos102.richLineCount Q' : ℝ) +
        ({L : AffineSubspace ℝ ℝ² | IsLine L ∧ q ∈ L ∧ 3 < Erdos102.pointsOn Q L}.ncard : ℝ) := by
    exact_mod_cast richLineCount_le_erase_add_deg Q q
  have hQ'_inv : Inv Q' := by
    dsimp only [Inv] at hQ_inv ⊢
    rw [hQ'_diff]
    dsimp only [n] at hQ_inv ⊢
    linarith
  have hQ'_mem : Q' ∈ Cands :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hQ'_sub, hQ'_inv⟩
  have hle_card := hQ_min Q' hQ'_mem
  omega
