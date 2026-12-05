import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R1_H3_R1

-- Reduction Erdos101.erdos_101.R2.H1.R3.H2.R1.H2.R1.H3.R1.H2.R1 of step Erdos101.erdos_101.R2.H1.R3.H2.R1.H2.R1.H3.R1.H2
-- Credit: @scott-cmd11

namespace OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R1_H3_R1_H2_R1

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles
open scoped Classical

private lemma explicitDisjoint_subset {α : Type*} {F₁ F : Finset (α × α × α)}
    (hsub : F₁ ⊆ F) (h : ExplicitDisjoint F) : ExplicitDisjoint F₁ :=
  ⟨fun _ _ _ _ h1 h2 => h.inj₀ (hsub h1) (hsub h2),
   fun _ _ _ _ h1 h2 => h.inj₁ (hsub h1) (hsub h2),
   fun _ _ _ _ h1 h2 => h.inj₂ (hsub h1) (hsub h2)⟩

private lemma line_eq_of_mem_pair {p₁ p₂ x y : ℝ²} (hxy : x ≠ y)
    (hx : x ∈ line[ℝ, p₁, p₂]) (hy : y ∈ line[ℝ, p₁, p₂]) :
    line[ℝ, x, y] = line[ℝ, p₁, p₂] := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hx hy
  rcases hx with ⟨tx, rfl⟩
  rcases hy with ⟨ty, rfl⟩
  have htxy : tx ≠ ty := fun h => hxy (by rw [h])
  have hsub : ty - tx ≠ 0 := sub_ne_zero.mpr (Ne.symm htxy)
  apply le_antisymm
  · rw [affineSpan_le]
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · exact mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨tx, rfl⟩
    · rw [Set.mem_singleton_iff.mp hz]
      exact mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨ty, rfl⟩
  · rw [affineSpan_le]
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · rw [SetLike.mem_coe, mem_affineSpan_pair_iff_exists_lineMap_eq]
      refine ⟨-tx / (ty - tx), ?_⟩
      ext i; simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [hsub]; ring
    · rw [Set.mem_singleton_iff.mp hz, SetLike.mem_coe, mem_affineSpan_pair_iff_exists_lineMap_eq]
      refine ⟨(1 - tx) / (ty - tx), ?_⟩
      ext i; simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [hsub]; ring

private lemma twelve_mul_card_le_sq {S : Finset ℝ²} {F : Finset (S × S × S)}
    (hinj : (F : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]))
    (h4 : ∀ e ∈ F, line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    12 * F.card ≤ S.card * (S.card - 1) := by
  let pairs : (S × S × S) → Finset (ℝ² × ℝ²) :=
    fun e => (S.filter (fun x => x ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)])).offDiag
  have h12 : ∀ e ∈ F, (pairs e).card = 12 := by
    intro e he
    have hcard4 : (S.filter (fun x => x ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)])).card = 4 := by
      have heset : ((S.filter (fun x => x ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) : Finset ℝ²) : Set ℝ²) =
          (line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] : Set ℝ²) ∩ S := by
        ext x; simp [and_comm]
      rw [← Set.ncard_coe_finset, heset]
      exact (h4 e he).2
    dsimp [pairs]
    rw [Finset.offDiag_card, hcard4]
  have hdisj : (F : Set (S × S × S)).PairwiseDisjoint pairs := by
    intro e₁ he₁ e₂ he₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro xy h1 h2
    obtain ⟨hx1, hy1, hxy⟩ := Finset.mem_offDiag.mp h1
    obtain ⟨hx2, hy2, _⟩ := Finset.mem_offDiag.mp h2
    have hl1 := line_eq_of_mem_pair hxy (Finset.mem_filter.mp hx1).2 (Finset.mem_filter.mp hy1).2
    have hl2 := line_eq_of_mem_pair hxy (Finset.mem_filter.mp hx2).2 (Finset.mem_filter.mp hy2).2
    exact hne (hinj he₁ he₂ (hl1.symm.trans hl2))
  have hsub : F.biUnion pairs ⊆ S.offDiag := by
    refine Finset.biUnion_subset.mpr (fun e _ xy hxy => ?_)
    obtain ⟨hx, hy, hne⟩ := Finset.mem_offDiag.mp hxy
    exact Finset.mem_offDiag.mpr ⟨(Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hy).1, hne⟩
  have hoff : S.offDiag.card = S.card * (S.card - 1) := by
    rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]
  calc 12 * F.card = ∑ _e ∈ F, 12 := by simp [mul_comm]
    _ = ∑ e ∈ F, (pairs e).card := Finset.sum_congr rfl (fun e he => (h12 e he).symm)
    _ = (F.biUnion pairs).card := (Finset.card_biUnion hdisj).symm
    _ ≤ S.offDiag.card := Finset.card_le_card hsub
    _ = S.card * (S.card - 1) := hoff

private def SlopeBranch (σ : ℝ) : Prop :=
  ∀ η₀ : ℝ, 0 < η₀ → η₀ ≤ 1 / 12 → ∃ k : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ F₁ : Finset (S × S × S), ExplicitDisjoint F₁ → (η₀ / 2) * (S.card : ℝ) ^ 2 ≤ F₁.card →
      12 * F₁.card ≤ S.card * (S.card - 1) →
      (F₁ : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
      (∀ e ∈ F₁, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
        line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        (e.1 : ℝ²) 0 ≠ (e.2.1 : ℝ²) 0 ∧ (e.1 : ℝ²) 1 ≠ (e.2.1 : ℝ²) 1 ∧
        0 < σ * ((e.2.1 : ℝ²) 0 - (e.1 : ℝ²) 0) * ((e.2.1 : ℝ²) 1 - (e.1 : ℝ²) 1) ∧
        (e.1 : ℝ²) 0 - (e.1 : ℝ²) 1 ≠ (e.2.1 : ℝ²) 0 - (e.2.1 : ℝ²) 1) →
      (∀ e ∈ F₁, (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
    let c : S → ℝ := fun s => (s : ℝ²) 0
    ∃ U ⊆ F₁, η * (S.card : ℝ) ^ 2 ≤ U.card ∧ ∃ K : Finset ℝˣ, K.card ≤ k ∧
      ∀ M : Finset (Finset (S × S × S)), (M : Set (Finset (S × S × S))).Pairwise Disjoint →
        (∀ E ∈ M, E ⊆ U ∧ ∃ x y z p q r : S,
          E = {(x, y, p), (x, q, z), (r, y, z)} ∧ (x, y, z) ∉ F₁ ∧
          (c q - c z) / (c q - c x) * ((c p - c x) / (c y - c p)) /
            ((c z - c r) / (c y - c r)) ∉ K.image (fun u : ℝˣ => (u : ℝ))) →
        6 * M.card ≤ U.card

/-- Positive-slope branch with `0 < η₀ ≤ 1 / 12`, `12 * F₁.card ≤ S.card * (S.card - 1)`, and density `η₀ / 2`. -/
def H1 : Prop := SlopeBranch 1

/-- Negative-slope branch with `0 < η₀ ≤ 1 / 12`, `12 * F₁.card ≤ S.card * (S.card - 1)`, and density `η₀ / 2`. -/
def H2 : Prop := SlopeBranch (-1)

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R1_H3_R1.H2 := by
  intro h1 h2 η₀ hη₀
  by_cases hη₀_le : η₀ ≤ 1 / 12
  · obtain ⟨k₁, η₁, hη₁, N₁, hN₁⟩ := h1 η₀ hη₀ hη₀_le
    obtain ⟨k₂, η₂, hη₂, N₂, hN₂⟩ := h2 η₀ hη₀ hη₀_le
    refine ⟨max k₁ k₂, min η₁ η₂, lt_min hη₁ hη₂, max N₁ N₂, ?_⟩
    intro S hS h5 F hdisj hFcard hinj hdist hcol
    have h12F : 12 * F.card ≤ S.card * (S.card - 1) :=
      twelve_mul_card_le_sq hinj (fun e he => (hdist e he).2.2.2.1)
    let Fpos := F.filter (fun e => 0 < ((e.2.1 : ℝ²) 0 - (e.1 : ℝ²) 0) * ((e.2.1 : ℝ²) 1 - (e.1 : ℝ²) 1))
    let Fneg := F.filter (fun e => ((e.2.1 : ℝ²) 0 - (e.1 : ℝ²) 0) * ((e.2.1 : ℝ²) 1 - (e.1 : ℝ²) 1) < 0)
    have hcov : F ⊆ Fpos ∪ Fneg := by
      intro e he
      have hne0 : (e.2.1 : ℝ²) 0 - (e.1 : ℝ²) 0 ≠ 0 := sub_ne_zero.mpr (Ne.symm (hdist e he).2.2.2.2.1)
      have hne1 : (e.2.1 : ℝ²) 1 - (e.1 : ℝ²) 1 ≠ 0 := sub_ne_zero.mpr (Ne.symm (hdist e he).2.2.2.2.2.1)
      simp only [Finset.mem_union, Fpos, Fneg, Finset.mem_filter]
      rcases lt_or_gt_of_ne (mul_ne_zero hne0 hne1) with hn | hp
      · right; exact ⟨he, hn⟩
      · left; exact ⟨he, hp⟩
    have hsum : (F.card : ℝ) ≤ (Fpos.card : ℝ) + (Fneg.card : ℝ) := by
      have hN : F.card ≤ Fpos.card + Fneg.card :=
        le_trans (Finset.card_le_card hcov) (Finset.card_union_le Fpos Fneg)
      exact_mod_cast hN
    have hN1S : N₁ ≤ S.card := le_trans (le_max_left N₁ N₂) hS
    have hN2S : N₂ ≤ S.card := le_trans (le_max_right N₁ N₂) hS
    have hFpos_sub : Fpos ⊆ F := Finset.filter_subset _ _
    have hFneg_sub : Fneg ⊆ F := Finset.filter_subset _ _
    by_cases hpos_big : (η₀ / 2) * (S.card : ℝ) ^ 2 ≤ (Fpos.card : ℝ)
    · have h12pos : 12 * Fpos.card ≤ S.card * (S.card - 1) :=
        le_trans (Nat.mul_le_mul_left 12 (Finset.card_le_card hFpos_sub)) h12F
      obtain ⟨U, hUFpos, hUcard, K, hKcard, hM⟩ := hN₁ S hN1S h5 Fpos
        (explicitDisjoint_subset hFpos_sub hdisj) hpos_big h12pos
        (hinj.mono (Finset.coe_subset.mpr hFpos_sub))
        (fun e he => by
          obtain ⟨h12, h13, h23, h4, hx, hy, hd⟩ := hdist e (hFpos_sub he)
          have hp := (Finset.mem_filter.mp he).2
          exact ⟨h12, h13, h23, h4, hx, hy, by linarith, hd⟩)
        (fun e he => hcol e (hFpos_sub he))
      refine ⟨U, Finset.Subset.trans hUFpos hFpos_sub, ?_, K, le_trans hKcard (le_max_left k₁ k₂), ?_⟩
      · have hmin : min η₁ η₂ ≤ η₁ := min_le_left η₁ η₂
        have hS2 : (0 : ℝ) ≤ (S.card : ℝ) ^ 2 := by positivity
        nlinarith
      · intro M hMdisj hME
        apply hM M hMdisj
        intro E hEM
        obtain ⟨hEU, x, y, z, p, q, r, hEeq, hnotF, hrat⟩ := hME E hEM
        exact ⟨hEU, x, y, z, p, q, r, hEeq, fun h => hnotF (hFpos_sub h), hrat⟩
    · have hneg_big : (η₀ / 2) * (S.card : ℝ) ^ 2 ≤ (Fneg.card : ℝ) := by linarith
      have h12neg : 12 * Fneg.card ≤ S.card * (S.card - 1) :=
        le_trans (Nat.mul_le_mul_left 12 (Finset.card_le_card hFneg_sub)) h12F
      obtain ⟨U, hUFneg, hUcard, K, hKcard, hM⟩ := hN₂ S hN2S h5 Fneg
        (explicitDisjoint_subset hFneg_sub hdisj) hneg_big h12neg
        (hinj.mono (Finset.coe_subset.mpr hFneg_sub))
        (fun e he => by
          obtain ⟨h12, h13, h23, h4, hx, hy, hd⟩ := hdist e (hFneg_sub he)
          have hn := (Finset.mem_filter.mp he).2
          exact ⟨h12, h13, h23, h4, hx, hy, by linarith, hd⟩)
        (fun e he => hcol e (hFneg_sub he))
      refine ⟨U, Finset.Subset.trans hUFneg hFneg_sub, ?_, K, le_trans hKcard (le_max_right k₁ k₂), ?_⟩
      · have hmin : min η₁ η₂ ≤ η₂ := min_le_right η₁ η₂
        have hS2 : (0 : ℝ) ≤ (S.card : ℝ) ^ 2 := by positivity
        nlinarith
      · intro M hMdisj hME
        apply hM M hMdisj
        intro E hEM
        obtain ⟨hEU, x, y, z, p, q, r, hEeq, hnotF, hrat⟩ := hME E hEM
        exact ⟨hEU, x, y, z, p, q, r, hEeq, fun h => hnotF (hFneg_sub h), hrat⟩
  · refine ⟨0, 1, by norm_num, 1, ?_⟩
    intro S hS _ F _ hFcard hinj hdist _
    have h12F : 12 * F.card ≤ S.card * (S.card - 1) :=
      twelve_mul_card_le_sq hinj (fun e he => (hdist e he).2.2.2.1)
    have h12sq : 12 * F.card ≤ S.card * S.card :=
      le_trans h12F (Nat.mul_le_mul_left S.card (Nat.sub_le S.card 1))
    have h12R : (12 : ℝ) * (F.card : ℝ) ≤ (S.card : ℝ) ^ 2 := by
      have h' : (12 * F.card : ℝ) ≤ (S.card * S.card : ℝ) := by exact_mod_cast h12sq
      linarith [sq (S.card : ℝ)]
    have hS1 : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hS
    have hS2 : (0 : ℝ) < (S.card : ℝ) ^ 2 := by positivity
    have hη_gt : 1 / 12 < η₀ := lt_of_not_ge hη₀_le
    exfalso
    nlinarith

end OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R1_H3_R1_H2_R1
