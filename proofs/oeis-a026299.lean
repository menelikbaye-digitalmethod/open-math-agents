import OMAStatements.S_oeis_a026299
open OMA.S_oeis_a026299 Finset

namespace OMA_A026299_Proof

def c : ℕ → ℤ → ℤ
  | 0, j => if j = 0 then 1 else 0
  | m + 1, j => c m (j - 1) + c m j + c m (j + 1)

theorem c_succ (m : ℕ) (j : ℤ) : c (m + 1) j = c m (j - 1) + c m j + c m (j + 1) := rfl

theorem c_symm : ∀ (m : ℕ) (j : ℤ), c m (-j) = c m j
  | 0, j => by simp only [c, neg_eq_zero]
  | m + 1, j => by
    rw [c_succ, c_succ, show -j - 1 = -(j + 1) by ring, show -j + 1 = -(j - 1) by ring,
      c_symm m, c_symm m, c_symm m]
    ring

theorem c_zero_gt : ∀ (m : ℕ) (j : ℤ), (m : ℤ) < j → c m j = 0
  | 0, j, h => by simp only [c]; split_ifs <;> omega
  | m + 1, j, h => by
    push_cast at h
    rw [c_succ, c_zero_gt m _ (by omega), c_zero_gt m _ (by omega), c_zero_gt m _ (by omega)]
    ring

theorem c_diag : ∀ m : ℕ, c m m = 1
  | 0 => by simp [c]
  | m + 1 => by
    rw [c_succ]
    push_cast
    rw [show (m : ℤ) + 1 - 1 = m by ring, c_diag m, c_zero_gt m ((m : ℤ) + 1) (by omega),
      c_zero_gt m ((m : ℤ) + 1 + 1) (by omega)]
    ring

theorem c_subdiag : ∀ m : ℕ, c m ((m : ℤ) - 1) = m
  | 0 => by simp [c]
  | m + 1 => by
    rw [c_succ]
    push_cast
    rw [show (m : ℤ) + 1 - 1 - 1 = m - 1 by ring, show (m : ℤ) + 1 - 1 + 1 = m + 1 by ring,
      show (m : ℤ) + 1 - 1 = m by ring, c_subdiag m, c_diag m,
      c_zero_gt m ((m : ℤ) + 1) (by omega)]
    ring

theorem c_deriv : ∀ (M : ℕ) (j : ℤ),
    (j - 1) * c M (j - 1) + j * c M j + (j + 1) * c M (j + 1) = M * (c M (j - 1) - c M (j + 1))
  | 0, j => by
    simp only [c, Nat.cast_zero, zero_mul]
    by_cases h1 : j - 1 = 0 <;> by_cases h2 : j = 0 <;> by_cases h3 : j + 1 = 0 <;>
      simp [h1, h2, h3] <;> omega
  | M + 1, j => by
    have h1 := c_deriv M (j - 1)
    have h2 := c_deriv M j
    have h3 := c_deriv M (j + 1)
    have s1 := c_succ M (j - 1)
    have s2 := c_succ M j
    have s3 := c_succ M (j + 1)
    simp only [sub_add_cancel, add_sub_cancel_right] at h1 h3 s1 s3
    push_cast
    linear_combination h1 + h2 + h3 + (-(M : ℤ) + j - 2) * s1 + j * s2 + ((M : ℤ) + j + 2) * s3

/-- Weighted reflected walk counts from the row-3 initial data `2, 2, 2, 1` (heights 0..3). -/
def W (L : ℕ) (h : ℤ) : ℤ :=
  2 * (c L h - c L (h + 2)) + 2 * (c L (h - 1) - c L (h + 3)) + 2 * (c L (h - 2) - c L (h + 4))
    + (c L (h - 3) - c L (h + 5))

theorem W_step (L : ℕ) (h : ℤ) : W (L + 1) h = W L (h - 1) + W L h + W L (h + 1) := by
  unfold W
  simp only [c_succ]
  ring_nf

theorem W_neg1 (L : ℕ) : W L (-1) = 0 := by
  unfold W
  have e1 := c_symm L 1
  have e2 := c_symm L 2
  have e3 := c_symm L 3
  have e4 := c_symm L 4
  norm_num at e1 e2 e3 e4 ⊢
  linarith

theorem W_top (L : ℕ) : W L ((L : ℤ) + 3) = 1 := by
  unfold W
  rw [show (L : ℤ) + 3 - 3 = L by ring, c_diag]
  rw [c_zero_gt L ((L : ℤ) + 3) (by omega), c_zero_gt L ((L : ℤ) + 3 + 2) (by omega),
    c_zero_gt L ((L : ℤ) + 3 - 1) (by omega), c_zero_gt L ((L : ℤ) + 3 + 3) (by omega),
    c_zero_gt L ((L : ℤ) + 3 - 2) (by omega), c_zero_gt L ((L : ℤ) + 3 + 4) (by omega),
    c_zero_gt L ((L : ℤ) + 3 + 5) (by omega)]
  ring

theorem W_top1 (L : ℕ) : W L ((L : ℤ) + 2) = L + 2 := by
  unfold W
  rw [show (L : ℤ) + 2 - 2 = L by ring, c_diag, show (L : ℤ) + 2 - 3 = L - 1 by ring, c_subdiag]
  rw [c_zero_gt L ((L : ℤ) + 2) (by omega), c_zero_gt L ((L : ℤ) + 2 + 2) (by omega),
    c_zero_gt L ((L : ℤ) + 2 - 1) (by omega), c_zero_gt L ((L : ℤ) + 2 + 3) (by omega),
    c_zero_gt L ((L : ℤ) + 2 + 4) (by omega), c_zero_gt L ((L : ℤ) + 2 + 5) (by omega)]
  ring

theorem T_W : ∀ L : ℕ, ∀ k ≤ L + 3, (T (L + 3) k : ℤ) = W L ((L : ℤ) + 3 - k) := by
  intro L
  induction L with
  | zero =>
    intro k hk
    interval_cases k <;> simp [T, W, c]
  | succ L ih =>
    intro k hk
    rw [show L + 1 + 3 = L + 4 by ring]
    match k, hk with
    | 0, _ =>
      simp only [T, Nat.cast_one, CharP.cast_eq_zero, sub_zero]
      push_cast
      rw [show (L : ℤ) + 1 + 3 = ((L + 1 : ℕ) : ℤ) + 3 by push_cast; ring, W_top]
    | 1, _ =>
      simp only [T]
      push_cast
      rw [show (L : ℤ) + 1 + 3 - 1 = ((L + 1 : ℕ) : ℤ) + 2 by push_cast; ring, W_top1]
      push_cast; ring
    | k + 2, hk =>
      rw [W_step]
      simp only [T]
      split_ifs with hd
      · have hk' : k = L + 2 := by omega
        subst hk'
        push_cast
        rw [ih (L + 2) (by omega), ih (L + 2 + 1) (by omega)]
        push_cast
        rw [show (L : ℤ) + 1 + 3 - (L + 2 + 2) - 1 = -1 by ring, W_neg1]
        ring_nf
      · push_cast
        rw [ih k (by omega), ih (k + 1) (by omega), ih (k + 2) (by omega)]
        push_cast
        ring_nf

theorem telesc (g : ℕ → ℤ) (s : ℕ) : ∀ N : ℕ,
    ∑ h ∈ range (N + 1), (g h - g (h + s)) = ∑ i ∈ range s, g i - ∑ i ∈ range s, g (N + 1 + i) := by
  intro N
  induction N with
  | zero =>
    have h := Finset.sum_range_sub (fun i => g i) s
    rw [sum_sub_distrib] at h
    have e : ∑ i ∈ range s, g (0 + 1 + i) = ∑ i ∈ range s, g (i + 1) :=
      sum_congr rfl (fun i _ => by ring_nf)
    rw [sum_range_one, e]
    simp only [zero_add] at h ⊢
    linarith
  | succ N ih =>
    rw [sum_range_succ, ih]
    have h := Finset.sum_range_sub (fun i => g (N + 1 + i)) s
    rw [sum_sub_distrib] at h
    have e1 : ∑ i ∈ range s, g (N + 1 + (i + 1)) = ∑ i ∈ range s, g (N + 1 + 1 + i) :=
      sum_congr rfl (fun i _ => by ring_nf)
    simp only [add_zero] at h
    rw [e1] at h
    linarith

theorem piece (x L : ℕ) (hx : x ≤ 3) :
    ∑ h ∈ range (L + 4), (c L ((h : ℤ) - x) - c L ((h : ℤ) + x + 2))
      = ∑ i ∈ range (2 * x + 2), c L ((i : ℤ) - x) := by
  have t := telesc (fun h => c L ((h : ℤ) - x)) (2 * x + 2) (L + 3)
  have e : ∀ h : ℕ, c L (((h + (2 * x + 2) : ℕ) : ℤ) - x) = c L ((h : ℤ) + x + 2) := by
    intro h; push_cast; ring_nf
  have tail : ∑ i ∈ range (2 * x + 2), c L (((L + 3 + 1 + i : ℕ) : ℤ) - x) = 0 :=
    sum_eq_zero (fun i hi => c_zero_gt L _ (by rw [mem_range] at hi; push_cast; omega))
  simp only [e] at t
  rw [tail, sub_zero] at t
  exact t

theorem sumW (L : ℕ) : ∑ h ∈ range (L + 4), W L h
    = 7 * c L 0 + 12 * c L 1 + 8 * c L 2 + 4 * c L 3 + c L 4 := by
  have p0 := piece 0 L (by norm_num)
  have p1 := piece 1 L (by norm_num)
  have p2 := piece 2 L (by norm_num)
  have p3 := piece 3 L (by norm_num)
  have hW : ∀ h ∈ range (L + 4), W L h =
      2 * (c L ((h : ℤ) - ((0 : ℕ) : ℤ)) - c L ((h : ℤ) + ((0 : ℕ) : ℤ) + 2))
      + 2 * (c L ((h : ℤ) - ((1 : ℕ) : ℤ)) - c L ((h : ℤ) + ((1 : ℕ) : ℤ) + 2))
      + 2 * (c L ((h : ℤ) - ((2 : ℕ) : ℤ)) - c L ((h : ℤ) + ((2 : ℕ) : ℤ) + 2))
      + (c L ((h : ℤ) - ((3 : ℕ) : ℤ)) - c L ((h : ℤ) + ((3 : ℕ) : ℤ) + 2)) := by
    intro h _
    unfold W
    push_cast
    ring_nf
  rw [sum_congr rfl hW, sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
    ← mul_sum, p0, p1, p2, p3]
  simp only [sum_range_succ, sum_range_zero]
  have s1 := c_symm L 1
  have s2 := c_symm L 2
  have s3 := c_symm L 3
  norm_num at s1 s2 s3 ⊢
  rw [s1, s2, s3]
  ring

theorem a_formula (L : ℕ) : (a (L + 2) : ℤ) = 7 * c L 0 + 12 * c L 1 + 8 * c L 2 + 4 * c L 3 + c L 4 := by
  unfold a
  rw [if_neg (by omega)]
  push_cast
  rw [show L + 2 + 2 = L + 4 by ring, show L + 2 + 1 = L + 3 by ring]
  rw [sum_congr rfl (fun k hk => T_W L k (by rw [mem_range] at hk; omega)), ← sumW L,
    ← Finset.sum_range_reflect]
  apply sum_congr rfl
  intro k hk
  rw [mem_range] at hk
  congr 1
  rw [Nat.cast_sub (by omega)]
  push_cast
  ring

theorem a1 : a 1 = 3 := by decide
theorem a2 : a 2 = 7 := by decide
theorem a3 : a 3 = 19 := by decide
theorem a4 : a 4 = 53 := by decide

theorem sol : type_of% @main := by
  intro n hn
  rcases (show n = 4 ∨ 5 ≤ n by omega) with rfl | h5
  · norm_num [a1, a2, a3, a4]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    rw [show m + 5 - 1 = (m + 2) + 2 by omega, show m + 5 - 2 = (m + 1) + 2 by omega,
      show m + 5 - 3 = m + 2 by omega]
    rw [show (a (m + 5) : ℤ) = (a ((m + 3) + 2) : ℤ) by rfl]
    rw [a_formula, a_formula, a_formula, a_formula]
    push_cast
    linear_combination (norm := ring_nf) (-7) * c_deriv m (-2)
      + (7*(m:ℤ) + 49) * c_succ m (-2)
      + (-12) * c_deriv m (-1)
      + (5*(m:ℤ) + 49) * c_succ m (-1)
      + (-8) * c_deriv m (0)
      + (-11*(m:ℤ) - 11) * c_succ m (0)
      + (-4) * c_deriv m (1)
      + (-23*(m:ℤ) - 59) * c_succ m (1)
      + (60) * c_symm m (1)
      + (6) * c_deriv m (2)
      + (-16*(m:ℤ) - 32) * c_succ m (2)
      + (60) * c_symm m (2)
      + (12) * c_deriv m (3)
      + (35 - (m:ℤ)) * c_succ m (3)
      + (28) * c_symm m (3)
      + (8) * c_deriv m (4)
      + (3*(m:ℤ) + 35) * c_succ m (4)
      + (4) * c_deriv m (5)
      + (3*(m:ℤ) + 23) * c_succ m (5)
      + (1) * c_deriv m (6)
      + ((m:ℤ) + 7) * c_succ m (6)
      + (7*(m:ℤ) + 49) * c_succ (m + 1) (-1)
      + (-2*(m:ℤ)) * c_succ (m + 1) (0)
      + (-9*(m:ℤ) - 39) * c_succ (m + 1) (1)
      + (16) * c_succ (m + 1) (2)
      + ((m:ℤ) + 15) * c_succ (m + 1) (3)
      + (2*(m:ℤ) + 16) * c_succ (m + 1) (4)
      + ((m:ℤ) + 7) * c_succ (m + 1) (5)
      + (7*(m:ℤ) + 49) * c_succ (m + 2) (0)
      + (12*(m:ℤ) + 84) * c_succ (m + 2) (1)
      + (8*(m:ℤ) + 56) * c_succ (m + 2) (2)
      + (4*(m:ℤ) + 28) * c_succ (m + 2) (3)
      + ((m:ℤ) + 7) * c_succ (m + 2) (4)
end OMA_A026299_Proof


theorem OMA.solution : type_of% @OMA.S_oeis_a026299.main := OMA_A026299_Proof.sol
