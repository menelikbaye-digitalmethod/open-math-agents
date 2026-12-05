import OMAReductions.R_Erdos142_erdos_142_variants_lower_R40

/-!
Pack extremizers on geometric scales into a single progression-free set. Its reciprocal
series controls the sum of the block densities, to which the monotone series test applies.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R40_H3_R1

open Erdos142 Filter R_Erdos142_erdos_142_variants_lower_R40
open scoped Topology

/-- The five-term case of the reciprocal-sum theorem. -/
def H1 : Prop :=
  ∀ A : Set ℕ, A.IsAPOfLengthFree 5 → Summable (A.indicator (fun x => (x : ℝ)⁻¹))

/-- The monotone case of Olivier's theorem, stated using bounded partial sums. -/
def H2 : Prop :=
  ∀ u : ℕ → ℝ, (∀ j, 0 ≤ u j) → Antitone u →
    (∃ M : ℝ, ∀ n : ℕ, ∑ j ∈ Finset.range n, u j ≤ M) →
    Tendsto (fun j : ℕ => (j : ℝ) * u j) atTop (𝓝 0)

/-- Any five-term progression in the infinite union already lies in a finite union. -/
lemma free_shifted_union (B : ℕ → Finset ℕ) (hB : ∀ j, B j ⊆ Finset.Icc 1 (4 ^ j))
    (hf : ∀ j, (B j : Set ℕ).IsAPOfLengthFree 5) :
    {x : ℕ | ∃ j : ℕ, x ∈ (B j).map (addLeftEmbedding (4 * 4 ^ j))}.IsAPOfLengthFree 5 := by
  apply (apFree_iff (by decide : 1 < 5)).mpr
  rintro ⟨a, d, hd, h⟩
  have hm (i : Fin 5) : ∃ j : ℕ, a + i.val * d ∈ (B j).map (addLeftEmbedding (4 * 4 ^ j)) :=
    h i i.isLt
  choose J hJ using hm
  have hfinite := shifted_blocks_free (by decide : 3 ≤ 5) (Finset.univ.image J) B hB hf
  apply (apFree_iff (by decide : 1 < 5)).mp hfinite
  refine ⟨a, d, hd, fun i hi => ?_⟩
  let t : Fin 5 := ⟨i, hi⟩
  exact Finset.mem_biUnion.mpr ⟨J t, Finset.mem_image_of_mem _ (Finset.mem_univ t), hJ t⟩

/-- A single reciprocal series bounds all partial sums of the extremal block densities. -/
lemma bounded_density_sums (hs : H1) :
    ∃ M : ℝ, ∀ n : ℕ, ∑ j ∈ Finset.range n, (r 5 (4 ^ j) : ℝ) / (4 : ℝ) ^ j ≤ M := by
  classical
  choose B hB hf hcard using fun j : ℕ => exists_maximizer (by decide : 1 < 5) (4 ^ j)
  let T (j : ℕ) := (B j).map (addLeftEmbedding (4 * 4 ^ j))
  let A : Set ℕ := {x | ∃ j, x ∈ T j}
  let w := A.indicator (fun x => (x : ℝ)⁻¹)
  have hw : Summable w := hs A (free_shifted_union B hB hf)
  have hw₀ (x : ℕ) : 0 ≤ w x := Set.indicator_nonneg (fun i _ => by positivity) x
  refine ⟨5 * ∑' x, w x, fun n => ?_⟩
  let I := Finset.range n
  have hmass (j : ℕ) : (r 5 (4 ^ j) : ℝ) / (4 : ℝ) ^ j ≤ 5 * ∑ x ∈ T j, w x := by
    have he (x : ℕ) (hx : x ∈ T j) : w x = (x : ℝ)⁻¹ :=
      Set.indicator_of_mem (show x ∈ A from ⟨j, hx⟩) _
    rw [Finset.sum_congr rfl he, hcard j]
    have h := shiftBlock_reciprocal_lower (hB j)
    rw [mul_comm (5 : ℝ), ← div_div, div_le_iff₀ (by norm_num : (0 : ℝ) < 5)] at h
    simpa [T, mul_comm (5 : ℝ)] using h
  calc
    _ ≤ ∑ j ∈ I, 5 * ∑ x ∈ T j, w x := Finset.sum_le_sum (fun j _ => hmass j)
    _ = 5 * ∑ x ∈ I.biUnion T, w x := by
      rw [← Finset.mul_sum, Finset.sum_biUnion (shiftBlocks_pairwiseDisjoint I B hB)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hw.sum_le_tsum _ (fun x _ => hw₀ x)) (by norm_num)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R40.H3 := by
  intro hs ho
  let u (j : ℕ) := (r 5 (4 ^ j) : ℝ) / (4 : ℝ) ^ j
  have hu := ho u (fun j => by dsimp [u]; positivity)
    (blockDensity_antitone (by decide : 1 < 5)) (bounded_density_sums hs)
  apply littleO_of_blockDensity (by decide : 1 < 5)
  intro ε hε
  exact (hu.eventually (gt_mem_nhds hε)).mono (fun _ h => le_of_lt h)

end OMA.R_Erdos142_erdos_142_variants_lower_R40_H3_R1
