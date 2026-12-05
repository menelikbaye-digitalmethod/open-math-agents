import OMAReductions.R_oeis_a333309_R1

namespace OMA
open S_oeis_a333309

lemma floor_steps (a : ℝ) (ha : 2 ≤ a) (hb : a ≤ 3) (n : ℕ) :
    (⌊(n : ℝ) * a⌋₊ - 1 < ⌊((n + 1 : ℕ) : ℝ) * a⌋₊ - 1) ∧
    (⌊((n + 1 : ℕ) : ℝ) * a⌋₊ - 1 ≤ (⌊(n : ℝ) * a⌋₊ - 1) + 3) := by
  have hn : 0 ≤ (n : ℝ) * a := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have hlow := Nat.floor_mono (show (n : ℝ) * a + (2 : ℕ) ≤ ((n + 1 : ℕ) : ℝ) * a by push_cast; nlinarith)
  have hupp := Nat.floor_mono (show ((n + 1 : ℕ) : ℝ) * a ≤ (n : ℝ) * a + (3 : ℕ) by push_cast; nlinarith)
  rw [Nat.floor_add_natCast hn] at hlow hupp
  omega

lemma w_steps (n : ℕ) : w n < w (n + 1) ∧ w (n + 1) ≤ w n + 3 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have hpos := Real.sqrt_nonneg (5 : ℝ)
  have ha : (2 : ℝ) ≤ ((1 + Real.sqrt 5) / 2)^2 := by nlinarith
  have hb : ((1 + Real.sqrt 5) / 2)^2 ≤ (3 : ℝ) := by nlinarith
  exact floor_steps _ ha hb n

end OMA

open OMA.S_oeis_a333309

theorem OMA.solution : OMA.R_oeis_a333309_R1.H1 := by
  unfold OMA.R_oeis_a333309_R1.H1 OMA.S_oeis_a333309.FibGaps
  intro x y hx hy hxy hgap
  obtain ⟨i, j, hi, hij, hx⟩ := hx
  have hz : w i + w (j + 1) ∈ S := ⟨i, j + 1, hi, by omega, rfl⟩
  have hs := OMA.w_steps j
  have hbound : y ≤ x + 3 := by
    by_contra hn
    have hlt : x < w i + w (j + 1) := by omega
    have hgt : w i + w (j + 1) < y := by omega
    exact hgap _ hlt hgt hz
  have hd : y - x = 1 ∨ y - x = 2 ∨ y - x = 3 := by omega
  rcases hd with hd | hd | hd
  · exact ⟨1, by simpa using hd⟩
  · exact ⟨3, by simpa [Nat.fib] using hd⟩
  · exact ⟨4, by simpa [Nat.fib] using hd⟩
