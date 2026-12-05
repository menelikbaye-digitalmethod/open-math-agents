import OMAReductions.R_Erdos142_erdos_142_variants_lower_R40

/-! Summing reciprocals over separated translates of extremizers controls the
series of their densities on intervals of length a power of four. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R40_H4_R1

open Erdos142 Filter OMA.R_Erdos142_erdos_142_variants_lower_R40
open scoped Topology

/-- The reciprocal-sum theorem for the progression lengths in question. -/
def H1 : Prop :=
  ∀ A : Set ℕ, ¬ Summable (A.indicator (fun n => (n : ℝ)⁻¹)) →
    ∀ k : ℕ, 6 ≤ k → ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A

/-- The terms of a decreasing nonnegative convergent series are little-o of 1/n. -/
def H2 : Prop :=
  ∀ f : ℕ → ℝ, (∀ n, 0 ≤ f n) → Antitone f → Summable f →
    Tendsto (fun n : ℕ => (n : ℝ) * f n) atTop (𝓝 0)

/-- Any finite progression in the infinite union would already occur in a finite union. -/
lemma shifted_union_free {k : ℕ} (hk : 3 ≤ k) (B : ℕ → Finset ℕ)
    (hB : ∀ j, B j ⊆ Finset.Icc 1 (4 ^ j))
    (hf : ∀ j, (B j : Set ℕ).IsAPOfLengthFree k) :
    ({x : ℕ | ∃ j : ℕ, x ∈ (B j).map (addLeftEmbedding (4 * 4 ^ j))}).IsAPOfLengthFree k := by
  apply (apFree_iff (by omega : 1 < k)).2
  rintro ⟨a, d, hd, h⟩
  choose! J hJ using h
  let I := (Finset.range k).image J
  apply (apFree_iff (by omega : 1 < k)).1 (shifted_blocks_free hk I B hB hf)
  refine ⟨a, d, hd, fun i hi => ?_⟩
  exact Finset.mem_biUnion.mpr
    ⟨J i, Finset.mem_image_of_mem J (Finset.mem_range.mpr hi), hJ i hi⟩

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R40.H4 := by
  classical
  intro hrec hdec k hk
  have hk' : 1 < k := by omega
  choose B hB hf hcard using fun j : ℕ => exists_maximizer hk' (4 ^ j)
  let A : Set ℕ := {x | ∃ j : ℕ, x ∈ (B j).map (addLeftEmbedding (4 * 4 ^ j))}
  let w := A.indicator (fun n => (n : ℝ)⁻¹)
  have hsum : Summable w := by
    by_contra h
    exact (apFree_iff hk').1 (shifted_union_free (by omega) B hB hf) (hrec A h k hk)
  have hw (n : ℕ) : 0 ≤ w n := Set.indicator_nonneg (fun i _ => by positivity) n
  let f := fun j : ℕ => (r k (4 ^ j) : ℝ) / (4 : ℝ) ^ j
  have hpos (j : ℕ) : 0 ≤ f j := by dsimp [f]; positivity
  have hseries : Summable f := by
    apply summable_of_sum_le (c := 5 * ∑' n, w n) hpos
    intro I
    let U := I.biUnion (fun j => (B j).map (addLeftEmbedding (4 * 4 ^ j)))
    have hmass (j : ℕ) :
        f j ≤ 5 * ∑ x ∈ (B j).map (addLeftEmbedding (4 * 4 ^ j)), w x := by
      have h := shiftBlock_reciprocal_lower (hB j)
      have he : ∀ x ∈ (B j).map (addLeftEmbedding (4 * 4 ^ j)), w x = (x : ℝ)⁻¹ :=
        fun x hx => Set.indicator_of_mem (show x ∈ A from ⟨j, hx⟩) _
      simp_rw [Finset.sum_congr rfl he]
      dsimp [f]
      rw [hcard j]
      rw [mul_comm (5 : ℝ), ← div_div] at h
      linarith
    calc
      ∑ j ∈ I, f j ≤ ∑ j ∈ I, 5 * ∑ x ∈ (B j).map (addLeftEmbedding (4 * 4 ^ j)), w x :=
        Finset.sum_le_sum (fun j _ => hmass j)
      _ = 5 * ∑ x ∈ U, w x := by
        rw [← Finset.mul_sum, Finset.sum_biUnion (shiftBlocks_pairwiseDisjoint I B hB)]
      _ ≤ 5 * ∑' n, w n := by
        exact mul_le_mul_of_nonneg_left (hsum.sum_le_tsum U (fun n _ => hw n)) (by norm_num)
  apply littleO_of_blockDensity hk'
  intro ε hε
  exact (hdec f hpos (blockDensity_antitone hk') hseries).eventually
    (eventually_lt_nhds hε) |>.mono fun _ h => h.le

end OMA.R_Erdos142_erdos_142_variants_lower_R40_H4_R1
