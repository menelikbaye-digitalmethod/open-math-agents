import OMAStatements.S_mo_52635
import Mathlib

open scoped BigOperators

theorem OMA.mo52635_var {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {N : ℕ}
    (w : Fin N → ℝ) (v : Fin N → E) (hv : ∑ i, w i • v i = 0) :
    ∑ i, ∑ j, w i * w j * ‖v i - v j‖ ^ 2 = 2 * (∑ i, w i) * ∑ i, w i * ‖v i‖ ^ 2 := by
  have h2 : ∑ i, ∑ j, w i * w j * inner ℝ (v i) (v j) = 0 := by
    have : ∑ i, ∑ j, w i * w j * inner ℝ (v i) (v j)
        = inner ℝ (∑ i, w i • v i) (∑ j, w j • v j) := by
      rw [sum_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [real_inner_smul_left, real_inner_smul_right]; ring
    rw [this, hv, inner_zero_left]
  have e : ∀ i j, w i * w j * ‖v i - v j‖ ^ 2
      = (w i * ‖v i‖ ^ 2) * w j - 2 * (w i * w j * inner ℝ (v i) (v j))
        + w i * (w j * ‖v j‖ ^ 2) := by
    intro i j
    rw [norm_sub_sq_real]; ring
  simp_rw [e]
  rw [Finset.sum_congr rfl fun i _ => (by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        ← Finset.mul_sum] : ∑ j, ((w i * ‖v i‖ ^ 2) * w j - 2 * (w i * w j * inner ℝ (v i) (v j))
        + w i * (w j * ‖v j‖ ^ 2)) = (w i * ‖v i‖ ^ 2) * ∑ j, w j
          - 2 * ∑ j, w i * w j * inner ℝ (v i) (v j) + w i * ∑ j, w j * ‖v j‖ ^ 2)]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h2, ← Finset.sum_mul,
    ← Finset.sum_mul]
  ring

theorem OMA.mo52635_path {E : Type*} [NormedAddCommGroup E] {n : ℕ} (d : Fin n → ℝ)
    (Y : Fin (n+1) → E)
    (hY : ∀ j : Fin n, ‖Y j.succ - Y j.castSucc‖ ≤ d j) :
    ∀ i j : Fin (n+1), i ≤ j → ‖Y j - Y i‖ ≤ Fin.partialSum d j - Fin.partialSum d i := by
  intro i j hij
  induction j using Fin.induction with
  | zero =>
    have : i = 0 := le_antisymm hij (Fin.zero_le _)
    subst this; simp
  | succ k ih =>
    rcases eq_or_lt_of_le hij with h | h
    · subst h; simp
    · have hik : i ≤ k.castSucc := by
        rw [Fin.lt_def] at h; rw [Fin.le_iff_val_le_val]; simp at h ⊢; omega
      have := ih hik
      rw [Fin.partialSum_succ]
      calc ‖Y k.succ - Y i‖ = ‖(Y k.succ - Y k.castSucc) + (Y k.castSucc - Y i)‖ := by
            rw [sub_add_sub_cancel]
        _ ≤ ‖Y k.succ - Y k.castSucc‖ + ‖Y k.castSucc - Y i‖ := norm_add_le _ _
        _ ≤ d k + (Fin.partialSum d k.castSucc - Fin.partialSum d i) := add_le_add (hY k) this
        _ = _ := by ring

theorem OMA.solution : type_of% @OMA.S_mo_52635.main := by
  intro n w d hw hd
  intro s c e X feasible V
  have hs : s = Fin.partialSum d := rfl
  have hc : c = (∑ i, w i * s i) / (∑ i, w i) := rfl
  have he : e = EuclideanSpace.single 0 (1 : ℝ) := rfl
  have hX : X = fun i => (s i - c) • e := rfl
  have hfeas : feasible = fun Y => (∀ j : Fin n, ‖Y j.succ - Y j.castSucc‖ ≤ d j) ∧
        (∑ i, w i • Y i) = 0 := rfl
  have hV : V = fun Y => ∑ i, w i * ‖Y i‖ ^ 2 := rfl
  have hW : 0 < ∑ i, w i := Finset.sum_pos (fun i _ => hw i) Finset.univ_nonempty
  have hnorm : ‖e‖ = 1 := by rw [he]; simp
  have hsum : ∑ i, w i * (s i - c) = 0 := by
    have : ∑ i, w i * (s i - c) = ∑ i, w i * s i - c * ∑ i, w i := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, hc, div_mul_cancel₀ _ hW.ne', sub_self]
  have hVX : V X = ∑ i, w i * (s i - c) ^ 2 := by
    rw [hV, hX]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only []
    rw [norm_smul, hnorm, mul_one, Real.norm_eq_abs, sq_abs]
  refine ⟨⟨?_, ?_⟩, hVX, ?_⟩
  · intro j
    rw [hX]
    simp only []
    rw [← sub_smul, norm_smul, hnorm, mul_one, hs, Fin.partialSum_succ, Real.norm_eq_abs]
    rw [show Fin.partialSum d j.castSucc + d j - c - (Fin.partialSum d j.castSucc - c) = d j by ring]
    rw [abs_of_nonneg (hd j)]
  · rw [hX]
    simp only []
    simp_rw [smul_smul]
    rw [← Finset.sum_smul, hsum, zero_smul]
  · intro Y hY
    rw [hfeas] at hY
    obtain ⟨hY1, hY2⟩ := hY
    have hpath := OMA.mo52635_path d Y hY1
    have hbound : ∀ i j, ‖Y i - Y j‖ ≤ ‖(s i - c) - (s j - c)‖ := by
      intro i j
      rw [Real.norm_eq_abs, sub_sub_sub_cancel_right, hs]
      rcases le_total i j with h | h
      · rw [norm_sub_rev]
        exact (hpath i j h).trans (by rw [abs_sub_comm]; exact le_abs_self _)
      · exact (hpath j i h).trans (le_abs_self _)
    have key : ∑ i, ∑ j, w i * w j * ‖Y i - Y j‖ ^ 2
        ≤ ∑ i, ∑ j, w i * w j * ‖(s i - c) - (s j - c)‖ ^ 2 := by
      apply Finset.sum_le_sum; intro i _; apply Finset.sum_le_sum; intro j _
      have := hbound i j
      have h0 : 0 ≤ w i * w j := mul_nonneg (hw i).le (hw j).le
      gcongr
    have hsum' : ∑ i, w i • (s i - c) = 0 := by
      simp only [smul_eq_mul]; exact hsum
    rw [OMA.mo52635_var w Y hY2, OMA.mo52635_var w (fun i => s i - c) hsum'] at key
    rw [hVX, hV]
    simp only []
    have key2 : ∑ i, w i * ‖Y i‖ ^ 2 ≤ ∑ i, w i * ‖s i - c‖ ^ 2 := by
      have h2W : 0 < 2 * ∑ i, w i := by linarith
      exact le_of_mul_le_mul_left key h2W
    refine key2.trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.norm_eq_abs, sq_abs]
