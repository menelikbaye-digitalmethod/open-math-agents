import OMAStatements.S_arxiv_1912_05319
import Mathlib

-- Theorems 2 and 6 of arXiv:1912.05319. With delta = alpha - pi the new error is delta - sin delta,
-- bounded by |delta|^3/6. On (0, pi) the iteration increases and stays below pi, so it converges
-- to a fixed point of x + sin x, which must be pi; the general case reduces to this by 2 pi-periodicity.

namespace OMA.Proof_arxiv_1912_05319

open Filter Topology Real

theorem cubic (α ε : ℝ) (h : |π - α| < ε) (_hε : ε < 1) :
    |π - (α + sin α)| < ε ^ 3 / 6 := by
  set δ := α - π with hδ
  have hα : α = δ + π := by rw [hδ]; ring
  have hsin : sin α = - sin δ := by rw [hα, sin_add_pi]
  have h1 : π - (α + sin α) = -(δ - sin δ) := by rw [hsin, hα]; ring
  rw [h1, abs_neg]
  have h2 : |δ| < ε := by rw [hδ, abs_sub_comm]; exact h
  have h3 : |δ| ^ 3 < ε ^ 3 := pow_lt_pow_left₀ h2 (abs_nonneg _) (by norm_num)
  calc |δ - sin δ| ≤ |δ| ^ 3 / 6 := abs_sub_sin_le δ
    _ < ε ^ 3 / 6 := by linarith

theorem limit_pos (a : ℕ → ℝ) (ha : ∀ k, a (k + 1) = a k + sin (a k))
    (h0 : 0 < a 0) (hπ : a 0 < π) : Tendsto a atTop (𝓝 π) := by
  have inv : ∀ k, 0 < a k ∧ a k < π := by
    intro k
    induction k with
    | zero => exact ⟨h0, hπ⟩
    | succ k ih =>
      obtain ⟨h1, h2⟩ := ih
      have hs : 0 < sin (a k) := sin_pos_of_pos_of_lt_pi h1 h2
      have hs' : sin (a k) < π - a k := by
        have := sin_lt (show 0 < π - a k by linarith)
        rwa [sin_pi_sub] at this
      rw [ha k]; constructor <;> linarith
  have mono : Monotone a := by
    apply monotone_nat_of_le_succ
    intro k
    rw [ha k]
    have := sin_pos_of_pos_of_lt_pi (inv k).1 (inv k).2
    linarith
  have bdd : BddAbove (Set.range a) := ⟨π, by rintro _ ⟨k, rfl⟩; exact (inv k).2.le⟩
  have ht := tendsto_atTop_ciSup mono bdd
  set L := ⨆ k, a k with hL
  have hL0 : a 0 ≤ L := le_ciSup bdd 0
  have hLπ : L ≤ π := ciSup_le fun k => (inv k).2.le
  -- L is a fixed point of x ↦ x + sin x
  have ht1 : Tendsto (fun k => a (k + 1)) atTop (𝓝 L) := ht.comp (tendsto_add_atTop_nat 1)
  have ht2 : Tendsto (fun k => a k + sin (a k)) atTop (𝓝 (L + sin L)) :=
    ht.add ((continuous_sin.tendsto L).comp ht)
  have heq : (fun k => a (k + 1)) = (fun k => a k + sin (a k)) := funext ha
  rw [heq] at ht1
  have hfix : L = L + sin L := tendsto_nhds_unique ht1 ht2
  have hsL : sin L = 0 := by linarith
  have : L = π := by
    by_contra hne
    have hlt : L < π := lt_of_le_of_ne hLπ hne
    have := sin_pos_of_pos_of_lt_pi (by linarith) hlt
    linarith
  rw [← this]; exact ht

theorem limit_neg (a : ℕ → ℝ) (ha : ∀ k, a (k + 1) = a k + sin (a k))
    (h0 : a 0 < 0) (hπ : -π < a 0) : Tendsto a atTop (𝓝 (-π)) := by
  have hb : ∀ k, (fun k => -a k) (k + 1) = (fun k => -a k) k + sin ((fun k => -a k) k) := by
    intro k; simp only [ha k, sin_neg]; ring
  have := limit_pos (fun k => -a k) hb (show 0 < -a 0 by linarith) (show -a 0 < π by linarith)
  have h2 := this.neg
  simp only [neg_neg] at h2
  exact h2

theorem conv (a : ℕ → ℝ) (ha : ∀ k, a (k + 1) = a k + sin (a k))
    (hne : ∀ n : ℤ, a 0 ≠ 2 * π * n) :
    ∃ n : ℤ, Tendsto a atTop (𝓝 (π + 2 * π * n)) := by
  have hpi : 0 < 2 * π := by linarith [pi_pos]
  set n : ℤ := ⌊(a 0 + π) / (2 * π)⌋ with hn
  have hn1 : (n : ℝ) ≤ (a 0 + π) / (2 * π) := Int.floor_le _
  have hn2 : (a 0 + π) / (2 * π) < n + 1 := Int.lt_floor_add_one _
  rw [le_div_iff₀ hpi] at hn1
  rw [div_lt_iff₀ hpi] at hn2
  set b : ℕ → ℝ := fun k => a k - 2 * π * n with hb
  have hbrec : ∀ k, b (k + 1) = b k + sin (b k) := by
    intro k
    simp only [hb, ha k]
    have : sin (a k - 2 * π * n) = sin (a k) := by
      rw [show a k - 2 * π * n = a k + ((-n : ℤ) : ℝ) * (2 * π) by push_cast; ring]
      exact sin_add_int_mul_two_pi _ _
    rw [this]; ring
  have hb0a : -π ≤ b 0 := by simp only [hb]; nlinarith
  have hb0b : b 0 < π := by simp only [hb]; nlinarith
  have hb0 : b 0 ≠ 0 := by
    simp only [hb]; intro h; exact hne n (by linarith)
  have hab : a = fun k => b k + 2 * π * n := by funext k; simp [hb]
  rcases lt_trichotomy (b 0) 0 with hlt | heq | hgt
  · rcases eq_or_lt_of_le hb0a with he | hlt'
    · -- b is constantly -π
      have hc : ∀ k, b k = -π := by
        intro k
        induction k with
        | zero => exact he.symm
        | succ k ih => rw [hbrec k, ih, sin_neg, sin_pi]; ring
      refine ⟨n - 1, ?_⟩
      rw [hab]
      have : (fun k => b k + 2 * π * n) = fun _ => π + 2 * π * ((n - 1 : ℤ) : ℝ) := by
        funext k; rw [hc k]; push_cast; ring
      rw [this]; exact tendsto_const_nhds
    · refine ⟨n - 1, ?_⟩
      have h := (limit_neg b hbrec hlt hlt').add_const (2 * π * n)
      rw [hab]
      convert h using 2
      push_cast; ring
  · exact absurd heq hb0
  · refine ⟨n, ?_⟩
    have h := (limit_pos b hbrec hgt hb0b).add_const (2 * π * n)
    rw [hab]
    exact h

theorem main_proof :
    (∀ α ε : ℝ, |Real.pi - α| < ε → ε < 1 →
      |Real.pi - (α + Real.sin α)| < ε ^ 3 / 6) ∧
    (∀ a : ℕ → ℝ, (∀ k, a (k + 1) = a k + Real.sin (a k)) →
      (∀ n : ℤ, a 0 ≠ 2 * Real.pi * n) →
      ∃ n : ℤ, Tendsto a atTop (𝓝 (Real.pi + 2 * Real.pi * n))) :=
  ⟨cubic, conv⟩

end OMA.Proof_arxiv_1912_05319

open OMA.Proof_arxiv_1912_05319 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1912_05319.main := main_proof
