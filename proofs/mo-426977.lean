import OMAStatements.S_mo_426977
import Mathlib
open Finset OMA.S_mo_426977
private theorem key {m k : ℕ} {i j : Fin (m+1)} {s t : Finset (Fin (m+1))}
    (hs : s ∈ (univ.erase i).powersetCard k) (ht : t ∈ (univ.erase j).powersetCard k)
    (h : (s, (univ.erase i) \ s) = (t, (univ.erase j) \ t)) : i = j ∧ s = t := by
  obtain ⟨rfl, hh⟩ := Prod.mk.inj h
  have he : univ.erase i = univ.erase j := by
    simpa [union_sdiff_of_subset (mem_powersetCard.mp hs).1, union_sdiff_of_subset (mem_powersetCard.mp ht).1] using congrArg (fun u => s ∪ u) hh
  exact ⟨by by_contra hn; have := Finset.ext_iff.mp he i; simp [hn] at this, rfl⟩
theorem OMA.solution : type_of% @OMA.S_mo_426977.main := by
  intro m k hk n ω
  classical
  let v (i : Fin (m+1)) (s : Finset (Fin (m+1))) : EuclideanSpace ℝ (Label m) := EuclideanSpace.single (s, (univ.erase i) \ s) ((-1 : ℝ)^(m+i.val) * n i)
  let A (i : Fin (m+1)) := (univ.erase i).powersetCard k
  have ort : ∀ i j s t, s ∈ A i → t ∈ A j → ¬ (i = j ∧ s = t) → inner ℝ (v i s) (v j t) = 0 := by
    intro i j s t hs ht hn
    dsimp only [v]
    rw [EuclideanSpace.inner_single_left, EuclideanSpace.single_apply, if_neg (fun h => hn (key hs ht h)), mul_zero]
  have E : ‖∑ i, ∑ s ∈ A i, v i s‖ ^ 2 = (m.choose k : ℝ) * ‖n‖^2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.real_norm_sq_eq n]
    simp only [sum_inner, inner_sum]
    trans ∑ i : Fin (m+1), ∑ s ∈ A i, (n i)^2
    · apply sum_congr rfl; intro i hi
      apply sum_congr rfl; intro s hs
      rw [sum_eq_single i, sum_eq_single s]
      · simp [v, real_inner_self_eq_norm_sq, EuclideanSpace.norm_single, norm_mul, Real.norm_eq_abs, abs_mul, abs_pow, sq_abs]
      · intro t ht h; exact ort _ _ _ _ ht hs (by aesop)
      · simp [hs]
      · intro j hj h; apply sum_eq_zero; intro t ht; exact ort _ _ _ _ ht hs (by aesop)
      · simp
    · simp [A, card_powersetCard, card_erase_of_mem, mul_sum]
  have H := congrArg Real.sqrt E
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)] at H
  unfold form
  rw [norm_smul, H]
  have hω : 0 ≤ ω := ENNReal.toReal_nonneg
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_eq_inv_mul]
