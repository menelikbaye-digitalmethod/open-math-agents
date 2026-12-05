import OMAStatements.S_mo_412654

-- Problem: convexity of the truncated Frobenius norm (MathOverflow 412654)
-- If min m n ≤ k every matrix has rank ≤ k, so the tail of the singular values vanishes.
-- Otherwise two partial diagonals of rank ≤ k have a midpoint of rank k + 1.

namespace OMA.P412654

open OMA.S_mo_412654 Matrix

theorem rk {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Module.finrank ℝ (LinearMap.range (Matrix.toEuclideanLin A)) = A.rank := by
  change Module.finrank ℝ (LinearMap.range (Matrix.toLpLin 2 2 A)) = _
  rw [Matrix.toLpLin_eq_toLin]
  exact (Matrix.rank_eq_finrank_range_toLin A _ _).symm

theorem tail_zero {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (h : A.rank ≤ k) :
    tailNorm k A = 0 := by
  unfold tailNorm
  rw [Finset.sum_eq_zero, Real.sqrt_zero]
  intro i hi
  have : (Matrix.toEuclideanLin A).singularValues i = 0 := by
    rw [LinearMap.singularValues_eq_zero_iff_le_finrank_range, rk]
    exact h.trans (Finset.mem_Ico.mp hi).1
  rw [this]; norm_num

def D (m n k s : ℕ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j => if i.val = j.val ∧ s ≤ i.val ∧ i.val < s + k then 1 else 0

theorem D_rank (m n k s : ℕ) : (D m n k s).rank ≤ k := by
  have h : D m n k s =
      (Matrix.of fun (i : Fin m) (a : Fin k) => if i.val = a.val + s then (1 : ℝ) else 0) *
      (Matrix.of fun (a : Fin k) (j : Fin n) => if j.val = a.val + s then (1 : ℝ) else 0) := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [D, Matrix.of_apply]
    split_ifs with hc
    · rw [Finset.sum_eq_single (⟨i.val - s, by omega⟩ : Fin k)]
      · rw [if_pos (by simp; omega), if_pos (by simp; omega), mul_one]
      · intro b _ hb
        rw [if_neg, zero_mul]
        intro hh
        exact hb (Fin.ext (by simp; omega))
      · intro hh; exact absurd (Finset.mem_univ _) hh
    · symm
      refine Finset.sum_eq_zero fun a _ => ?_
      by_cases h1 : i.val = a.val + s
      · rw [if_pos h1, if_neg, mul_zero]
        intro h2
        exact hc ⟨by omega, by omega, by have := a.isLt; omega⟩
      · rw [if_neg h1, zero_mul]
  rw [h]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)

theorem mid_rank {m n k : ℕ} (hk : 0 < k) (hm : k < m) (hn : k < n) :
    k + 1 ≤ ((1 / 2 : ℝ) • D m n k 0 + (1 / 2 : ℝ) • D m n k 1).rank := by
  have hsub : ((1 / 2 : ℝ) • D m n k 0 + (1 / 2 : ℝ) • D m n k 1).submatrix
      (Fin.castLE (show k + 1 ≤ m by omega)) (Fin.castLE (show k + 1 ≤ n by omega)) =
      Matrix.diagonal fun a : Fin (k + 1) =>
        (if a.val < k then (1 / 2 : ℝ) else 0) + (if 1 ≤ a.val then (1 / 2 : ℝ) else 0) := by
    ext a b
    by_cases hab : a = b
    · subst hab
      simp [D, add_comm 1 k, Nat.lt_succ_iff.mp a.isLt]
    · have : a.val ≠ b.val := fun h => hab (Fin.ext h)
      simp [D, hab, this]
  have hle := Matrix.rank_submatrix_le ((1 / 2 : ℝ) • D m n k 0 + (1 / 2 : ℝ) • D m n k 1)
    (Fin.castLE (show k + 1 ≤ m by omega)) (Fin.castLE (show k + 1 ≤ n by omega))
  rw [hsub, Matrix.rank_diagonal] at hle
  have hall : ∀ a : Fin (k + 1),
      (if a.val < k then (1 / 2 : ℝ) else 0) + (if 1 ≤ a.val then (1 / 2 : ℝ) else 0) ≠ 0 := by
    intro a
    by_cases h1 : a.val < k <;> by_cases h2 : 1 ≤ a.val <;> simp [h1, h2]
    omega
  rw [Fintype.card_subtype, Finset.filter_true_of_mem (fun a _ => hall a), Finset.card_univ,
    Fintype.card_fin] at hle
  exact hle

end OMA.P412654

open OMA.S_mo_412654 OMA.P412654 in
theorem OMA.solution : type_of% @OMA.S_mo_412654.main := by
  intro m n k hk
  constructor
  · intro hconv
    by_contra hlt
    rw [not_le, lt_min_iff] at hlt
    have h := hconv.2 (Set.mem_univ (D m n k 0)) (Set.mem_univ (D m n k 1))
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    rw [tail_zero _ (D_rank m n k 0), tail_zero _ (D_rank m n k 1), smul_zero,
      add_zero] at h
    have hpos : 0 < (Matrix.toEuclideanLin
        ((1 / 2 : ℝ) • D m n k 0 + (1 / 2 : ℝ) • D m n k 1)).singularValues k := by
      rw [LinearMap.singularValues_pos_iff_lt_finrank_range, rk]
      exact mid_rank hk hlt.1 hlt.2
    have : 0 < tailNorm k ((1 / 2 : ℝ) • D m n k 0 + (1 / 2 : ℝ) • D m n k 1) := by
      unfold tailNorm
      refine Real.sqrt_pos.mpr (lt_of_lt_of_le (pow_pos hpos 2) ?_)
      exact Finset.single_le_sum (f := fun i => ((Matrix.toEuclideanLin
        ((1 / 2 : ℝ) • D m n k 0 + (1 / 2 : ℝ) • D m n k 1)).singularValues i) ^ 2)
        (fun i _ => sq_nonneg _) (Finset.mem_Ico.mpr ⟨le_rfl, hlt.1⟩)
    linarith
  · intro hmin
    have hz : tailNorm (m := m) (n := n) k = fun _ => 0 := by
      funext A
      refine tail_zero A (le_trans ?_ hmin)
      exact le_min (Matrix.rank_le_height A) (Matrix.rank_le_width A)
    rw [hz]
    exact convexOn_const 0 convex_univ
