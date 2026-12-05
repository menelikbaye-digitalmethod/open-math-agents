import OMAStatements.S_mo_449721
import Mathlib

namespace OMA.P449721
open OMA.S_mo_449721
open scoped ENNReal

lemma loc_le {d : ℕ} (α : ℝ) (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    holderLoc α g ≤ holder α g := by
  unfold holderLoc holder
  refine iSup₂_mono fun x y => iSup_mono fun h => iSup_le fun _ => le_rfl

lemma glob_le {d : ℕ} (α : ℝ) (hα : 0 < α) (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    holder α g ≤ holderLoc α g + 2 * supNorm g := by
  unfold holder
  refine iSup_le fun x => iSup_le fun y => iSup_le fun hxy => ?_
  rcases le_or_gt (dist x y) 1 with h1 | h1
  · refine le_trans ?_ le_self_add
    unfold holderLoc
    exact le_iSup_of_le x (le_iSup_of_le y (le_iSup_of_le hxy (le_iSup_of_le h1 le_rfl)))
  · refine le_trans ?_ le_add_self
    have hp : 1 ≤ dist x y ^ α := Real.one_le_rpow h1.le hα.le
    have hq : |g x - g y| / dist x y ^ α ≤ |g x| + |g y| := by
      rw [div_le_iff₀ (by linarith)]
      calc |g x - g y| ≤ |g x| + |g y| := abs_sub _ _
        _ = (|g x| + |g y|) * 1 := by ring
        _ ≤ (|g x| + |g y|) * dist x y ^ α :=
          mul_le_mul_of_nonneg_left hp (by positivity)
    calc ENNReal.ofReal (|g x - g y| / dist x y ^ α) ≤ ENNReal.ofReal (|g x| + |g y|) :=
          ENNReal.ofReal_le_ofReal hq
      _ = ENNReal.ofReal |g x| + ENNReal.ofReal |g y| :=
          ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)
      _ ≤ supNorm g + supNorm g := by
          unfold supNorm
          exact add_le_add (le_iSup (fun z => ENNReal.ofReal |g z|) x)
            (le_iSup (fun z => ENNReal.ofReal |g z|) y)
      _ = 2 * supNorm g := by rw [two_mul]

lemma eq_sub_le (d j : ℕ) : idxEq d j ⊆ idxLe d j := by
  intro k hk
  simp only [idxEq, idxLe, Finset.mem_filter] at hk ⊢
  exact ⟨hk.1, hk.2.le⟩

end OMA.P449721

open OMA.S_mo_449721 OMA.P449721 in
theorem OMA.solution : type_of% @OMA.S_mo_449721.main := by
  intro α hα _ d j _ _
  refine ⟨3, by simp, fun f _ => ⟨?_, ?_⟩⟩
  · unfold normH normC
    gcongr with k hk
    exact loc_le α _
  · set S := ∑ k ∈ idxLe d j, supNorm (D k f)
    set L := ∑ k ∈ idxEq d j, holderLoc α (D k f)
    have h1 : ∑ k ∈ idxEq d j, holder α (D k f) ≤ L + 2 * S := by
      calc ∑ k ∈ idxEq d j, holder α (D k f)
          ≤ ∑ k ∈ idxEq d j, (holderLoc α (D k f) + 2 * supNorm (D k f)) :=
            Finset.sum_le_sum fun k _ => glob_le α hα _
        _ = L + 2 * ∑ k ∈ idxEq d j, supNorm (D k f) := by
            rw [Finset.sum_add_distrib, Finset.mul_sum]
        _ ≤ L + 2 * S := by
            gcongr
            exact Finset.sum_le_sum_of_subset (eq_sub_le d j)
    unfold normC normH
    calc S + ∑ k ∈ idxEq d j, holder α (D k f) ≤ S + (L + 2 * S) := by gcongr
      _ ≤ 3 * (S + L) := by
          have : S + (L + 2 * S) = 3 * S + L := by ring
          rw [this, mul_add]
          gcongr
          calc L = 1 * L := (one_mul L).symm
            _ ≤ 3 * L := by gcongr; norm_num
