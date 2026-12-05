import FormalConjectures.ErdosProblems.«669»

/-! Each line is spanned by a pair. On the parabola the pair is recovered by intersection. -/

-- Shortens the existing Lean argument. The first proof is credited to @Genbox.

open Erdos669 EuclideanGeometry Finset

theorem OMA.solution : type_of% @Erdos669.erdos_669.variants.k_two := by
  classical
  intro n
  let span (U : Finset ℝ²) := affineSpan ℝ (U : Set ℝ²)
  have pairs (S : Finset ℝ²) : linesWithAtLeastPointsFor 2 S ⊆
      span '' (S.powersetCard 2 : Set _) := by
    rintro _ ⟨⟨p, hp, q, hq, hpq, rfl⟩, _⟩
    exact ⟨{p, q}, mem_powersetCard.2 ⟨insert_subset hp (singleton_subset_iff.2 hq),
      card_pair_eq_two_iff.2 hpq⟩, by simp [span]⟩
  have upper : maxLinesAtLeast 2 n ≤ n.choose 2 := by
    refine csSup_le' ?_
    rintro _ ⟨S, rfl, rfl⟩
    simpa [Set.ncard_coe_finset, card_powersetCard] using
      (Set.ncard_le_ncard (pairs S) ((S.powersetCard 2).finite_toSet.image span)).trans
        (Set.ncard_image_le (S.powersetCard 2).finite_toSet)
  let pt (x : ℝ) : ℝ² := WithLp.toLp 2 ![x, x ^ 2]
  let S := (range n).map (⟨fun j : ℕ => pt j, fun x y h => by
    exact_mod_cast (show (x : ℝ) = y by simpa [pt] using congrArg (· 0) h)⟩ : ℕ ↪ ℝ²)
  have onParabola {p} (hp : p ∈ S) : ∃ x : ℝ, pt x = p := by
    obtain ⟨j, _, rfl⟩ := mem_map.1 hp
    exact ⟨j, rfl⟩
  have pairLine {U : Finset ℝ²} (hU : U ∈ S.powersetCard 2) :
      span U ∈ linesWithPointsFor 2 S ∧ (span U : Set ℝ²) ∩ S = U := by
    obtain ⟨hUS, hc⟩ := mem_powersetCard.1 hU
    obtain ⟨p, q, hpq, rfl⟩ := card_eq_two.1 hc
    have hp := hUS (by simp : p ∈ {p, q})
    have hq := hUS (by simp : q ∈ {p, q})
    have h : (span {p, q} : Set ℝ²) ∩ S = ({p, q} : Finset ℝ²) := by
      refine Set.Subset.antisymm ?_ fun _ hz => ⟨subset_affineSpan ℝ _ hz, hUS hz⟩
      rintro z ⟨hz, hzS⟩
      obtain ⟨x, rfl⟩ := onParabola hp
      obtain ⟨y, rfl⟩ := onParabola hq
      obtain ⟨w, rfl⟩ := onParabola hzS
      obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1
        (by simpa [span] using hz : pt w ∈ line[ℝ, pt x, pt y])
      have h₀ := congrArg (· 0) ht
      have h₁ := congrArg (· 1) ht
      simp [AffineMap.lineMap_apply_module, pt, PiLp.add_apply, PiLp.smul_apply] at h₀ h₁
      have h : (w - x) * (w - y) = 0 := by linear_combination (x + y) * h₀ - h₁
      rcases mul_eq_zero.1 h with h | h <;> simp [sub_eq_zero.1 h]
    exact ⟨⟨⟨p, hp, q, hq, hpq, by simp [span]⟩, by rwa [h, Set.ncard_coe_finset]⟩, h⟩
  have injective : Set.InjOn span (S.powersetCard 2 : Set _) :=
    fun U hU V hV h => Finset.coe_injective (by rw [← (pairLine hU).2, ← (pairLine hV).2, h])
  have lower : n.choose 2 ≤ maxLinesExactly 2 n := by
    refine le_csSup (lineCountsExactly_bddAbove 2 n) ⟨S, by simp [S], ?_⟩
    have full : linesWithPointsFor 2 S = span '' (S.powersetCard 2 : Set _) := by
      refine Set.Subset.antisymm ((linesWithPointsFor_subset_linesWithAtLeastPointsFor 2 S).trans (pairs S)) ?_
      rintro _ ⟨_, hU, rfl⟩
      exact (pairLine hU).1
    rw [full, injective.ncard_image, Set.ncard_coe_finset, card_powersetCard]
    simp [S]
  have := erdos_669.variants.exactly_le_atLeast 2 n
  omega
