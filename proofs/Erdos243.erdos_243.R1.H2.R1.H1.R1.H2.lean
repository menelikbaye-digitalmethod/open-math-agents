import OMAReductions.R_Erdos243_erdos_243_R1_H2_R1_H1_R1
import Mathlib

/-!
Mixed near-Sylvester regime of Erdos 243, step H2.

With e n = c (n+1) - c n, an index n with a (n+1) = a n ^ 2 - a n + 1 gives
e (n+1) = a n ^ 2 * e n.  The near-Sylvester hypothesis with k = 2 forces
a (n+1) ≥ 4 * a n for large n, while the vanishing relative increments with
k = 1 give c (n+1) < 2 * c n.  So a n ^ 2 eventually exceeds c (n+1), and at a
late exact Sylvester index a nonzero increment e n would give
|e (n+1)| ≥ a n ^ 2 > c (n+1), against k = 1.  A zero increment makes the tail
stationary and exactly Sylvester, against the infinitely many strict indices.
-/

theorem OMA.solution : OMA.R_Erdos243_erdos_243_R1_H2_R1_H1_R1.H2 := by
  intro a c d ha hc hd hrec1 hrec2 hrel _hsub heq hlt hnear _hdiv
  obtain ⟨N1, hN1⟩ := hrel 1
  obtain ⟨N2, hN2⟩ := hnear 2
  have hage : ∀ n, n ≤ a n := fun n => ha.le_apply
  have hcen : ∀ n ≥ N1, c (n + 1) < 2 * c n := by
    intro n hn
    have := (hN1 n hn).1
    omega
  obtain ⟨M, hM1, hM2, hM8⟩ : ∃ M, N1 ≤ M ∧ N2 ≤ M ∧ 8 ≤ M :=
    ⟨N1 + N2 + 8, by omega, by omega, by omega⟩
  have hgrow : ∀ n ≥ M, 4 * a n ≤ a (n + 1) := by
    intro n hn
    have h8 : 8 ≤ a n := by have := hage n; omega
    have h2 := hN2 n (by omega)
    have hsq : 8 * a n ≤ a n * a n := Nat.mul_le_mul_right _ h8
    generalize a n * a n = s at h2 hsq
    omega
  have hA : ∀ j, 8 * 4 ^ j ≤ a (M + j) := by
    intro j
    induction j with
    | zero => have := hage M; simp; omega
    | succ j ih =>
      have h := hgrow (M + j) (by omega)
      have e : M + (j + 1) = M + j + 1 := rfl
      rw [e, pow_succ]
      omega
  have hC : ∀ j, c (M + j) ≤ 2 ^ j * c M := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have h := hcen (M + j) (by omega)
      have e : M + (j + 1) = M + j + 1 := rfl
      have e2 : 2 ^ (j + 1) * c M = 2 * (2 ^ j * c M) := by ring
      rw [e, e2]
      omega
  obtain ⟨n, hn, hneq⟩ := heq (M + c M + 1)
  by_cases hst : c (n + 1) = c n
  · have hall := OMA.R_Erdos243_erdos_243_R1.stationaryTail (start := n) hc
      (fun m hm => hcen m (by omega)) hrec1 hrec2 hst
    obtain ⟨m, hm, hmlt⟩ := hlt n
    have h1 := (hall m hm).2
    rw [Nat.mul_sub_one] at h1
    omega
  · -- the increment identity at an exact Sylvester index
    have han : 1 ≤ a n := by have := hage n; omega
    have hsum : a (n + 1) + a n = a n * a n + 1 := by
      have hle : a n ≤ a n * a n := Nat.le_mul_self _
      generalize a n * a n = s at hneq hle
      omega
    have hsum' : (a (n + 1) : ℤ) + a n = a n * a n + 1 := by exact_mod_cast hsum
    have h1' : (c (n + 1) : ℤ) + d n = a n * c n := by exact_mod_cast hrec1 n
    have h2' : (c (n + 1 + 1) : ℤ) + d (n + 1) = a (n + 1) * c (n + 1) := by
      exact_mod_cast hrec1 (n + 1)
    have h3' : (d (n + 1) : ℤ) = a n * d n := by exact_mod_cast hrec2 n
    have E : (c (n + 1 + 1) : ℤ) - c (n + 1) = (a n : ℤ) ^ 2 * ((c (n + 1) : ℤ) - c n) := by
      linear_combination h2' - h3' - (a n : ℤ) * h1' + (c (n + 1) : ℤ) * hsum'
    have hz : ((c (n + 1 + 1) : ℤ) - c (n + 1)) < c (n + 1) ∧
        ((c (n + 1) : ℤ) - c (n + 1 + 1)) < c (n + 1) := by
      have := hN1 (n + 1) (by omega)
      omega
    have hs : (0 : ℤ) ≤ (a n : ℤ) ^ 2 := sq_nonneg _
    have key : (a n : ℤ) ^ 2 < c (n + 1) := by
      have hne : (c (n + 1) : ℤ) ≠ c n := by exact_mod_cast hst
      rcases lt_or_gt_of_ne hne with h | h
      · have hp := mul_nonneg hs (by linarith : (0 : ℤ) ≤ (c n : ℤ) - c (n + 1) - 1)
        nlinarith [hz.2]
      · have hp := mul_nonneg hs (by linarith : (0 : ℤ) ≤ (c (n + 1) : ℤ) - c n - 1)
        nlinarith [hz.1]
    have key' : a n ^ 2 < c (n + 1) := by exact_mod_cast key
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show M ≤ n by omega)
    have hj : c M ≤ j := by omega
    have hc' : c (M + j + 1) ≤ 2 ^ (j + 1) * c M := hC (j + 1)
    have h8 : j < 8 ^ j := Nat.lt_pow_self (by norm_num)
    have hsq : (8 * 4 ^ j) ^ 2 ≤ a (M + j) ^ 2 := Nat.pow_le_pow_left (hA j) 2
    have e1 : (8 * 4 ^ j) ^ 2 = 64 * (2 ^ j * 8 ^ j) := by
      have : (2 : ℕ) ^ j * 8 ^ j = 4 ^ j * 4 ^ j := by
        rw [← mul_pow, ← mul_pow]; norm_num
      rw [this]; ring
    have e2 : 2 ^ (j + 1) * c M = 2 * (2 ^ j * c M) := by ring
    have hP : 2 ^ j * c M ≤ 2 ^ j * 8 ^ j := Nat.mul_le_mul_left _ (by omega)
    have hpos : 0 < 2 ^ j * 8 ^ j := by positivity
    rw [e1] at hsq
    rw [e2] at hc'
    generalize 2 ^ j * 8 ^ j = P at hsq hP hpos
    generalize 2 ^ j * c M = Q at hc' hP
    omega
