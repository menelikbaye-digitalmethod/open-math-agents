import OMAReductions.R_Erdos420_erdos_420_parts_ii_R2
import Mathlib

-- Step Erdos420.erdos_420.parts.ii.R2.H1: hypothesis H1 of reduction Erdos420.erdos_420.parts.ii.R2
-- Credit: @muhuuh
-- Adapted from our accepted proof of Erdos420.erdos_420.parts.iii.R2.H1 (here f = log is fixed).
-- Given x > 1 and ε > 0 take b > 2/ε and a = ⌊x b⌋ + 1, so 1 < x < a/b ≤ x + 1/b and b < a. The integer core
-- at (a, b, k) with 1/(k+1) < ε/2 gives n with |F(n) - a/b| = |N b - a D| / (b D) < 1/(k+1); hence
-- |x - F(n)| < ε/2 + ε/2.

open Filter
open scoped ArithmeticFunction.sigma

theorem OMA.solution : OMA.R_Erdos420_erdos_420_parts_ii_R2.H1 := by
  intro hcore x hx
  rw [Set.mem_Ioi] at hx
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨b, hb⟩ := exists_nat_gt (2 / ε)
  have hb0 : (0 : ℝ) < b := lt_trans (div_pos two_pos hε) hb
  have hbpos : 0 < b := by exact_mod_cast hb0
  have hxb : 0 ≤ x * b := mul_nonneg (by linarith) hb0.le
  have ha1 : x * b < ((⌊x * b⌋₊ + 1 : ℕ) : ℝ) := by
    push_cast
    exact Nat.lt_floor_add_one (x * b)
  have ha2 : ((⌊x * b⌋₊ + 1 : ℕ) : ℝ) ≤ x * b + 1 := by
    push_cast
    linarith [Nat.floor_le hxb]
  generalize ⌊x * b⌋₊ + 1 = a at ha1 ha2
  have hab : b < a := by
    have : (b : ℝ) < a := by nlinarith
    exact_mod_cast this
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hε)
  obtain ⟨n, hn⟩ := hcore a b k hbpos hab
  refine ⟨Erdos420.F (fun m ↦ Real.log m) n, ⟨n, rfl⟩, ?_⟩
  unfold Erdos420.F
  try beta_reduce
  generalize (σ 0 (n + ⌊Real.log (n : ℝ)⌋₊).factorial : ℕ) = N at hn ⊢
  generalize (σ 0 n.factorial : ℕ) = D at hn ⊢
  have hR : ((k : ℝ) + 1) * |(N : ℝ) * b - a * D| < b * D := by
    have := (Int.cast_lt (R := ℝ)).mpr hn
    push_cast at this
    exact this
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hbD : (0 : ℝ) < b * D := lt_of_le_of_lt (by positivity) hR
  have hD : (0 : ℝ) < D := by
    rcases (Nat.eq_zero_or_pos D) with h | h
    · rw [h] at hbD; simp at hbD
    · exact_mod_cast h
  have key : |(N : ℝ) / D - a / b| < 1 / ((k : ℝ) + 1) := by
    rw [div_sub_div _ _ hD.ne' hb0.ne', abs_div, abs_of_pos (mul_pos hD hb0),
      div_lt_div_iff₀ (mul_pos hD hb0) hk1]
    have e : (N : ℝ) * b - D * a = (N : ℝ) * b - a * D := by ring
    rw [e]
    linarith [hR]
  have hxa : |x - a / b| < ε / 2 := by
    have h1 : x < a / b := by rw [lt_div_iff₀ hb0]; exact ha1
    have h2 : (a : ℝ) / b ≤ x + 1 / b := by
      rw [div_le_iff₀ hb0, add_mul, one_div, inv_mul_cancel₀ hb0.ne']
      exact ha2
    have h3 : 1 / (b : ℝ) < ε / 2 := by
      rw [div_lt_iff₀ hb0]
      have := (div_lt_iff₀ hε).mp hb
      linarith
    rw [abs_sub_comm, abs_of_pos (by linarith)]
    linarith
  rw [Real.dist_eq]
  calc |x - (N : ℝ) / D| = |(x - a / b) + (a / b - (N : ℝ) / D)| := by congr 1; ring
    _ ≤ |x - a / b| + |a / b - (N : ℝ) / D| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := by
        rw [abs_sub_comm (a / b : ℝ)]
        exact add_lt_add hxa (lt_trans key hk)
    _ = ε := by ring
