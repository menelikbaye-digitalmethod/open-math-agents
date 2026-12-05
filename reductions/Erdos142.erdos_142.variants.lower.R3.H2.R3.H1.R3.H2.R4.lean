import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H1_R3

/-!
# Ternary logarithmic saving for four-term progressions from summable ternary densities

The target is step H2 of reduction R3.H2.R3.H1.R3 of Erdős 142: for every η > 0,
r_4(3^m) ≤ η * 3^m / m for all large m.

This file proves that the saving follows from the summability of the normalized extremal numbers
a_m = r_4(3^m) / 3^m, the ternary analogue of the quantity used in reduction R2.H1.R1 on the
scales 4^j. The argument is Olivier's theorem: a_m is nonnegative, and it is nonincreasing because
[1, 3M] is covered by three translates of [1, M], so r_4(3M) ≤ 3 r_4(M). For a nonincreasing
summable sequence the window m/2 < j ≤ m has at least m/2 terms, each at least a_m, and the
window is a piece of a tail of a convergent series; hence m * a_m tends to zero.

The summability hypothesis is strictly weaker in form than any pointwise rate on the scales 3^m
of the shape 1 / m^(1 + c), so this joins the ternary branch R3.H2.R3.H1.R3 to the summability
statements of the R2 branch. H1 is the open analytic input; H2 is the elementary covering bound.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H1_R3_H2_R4

open Erdos142 Filter

/-- The four-term extremal densities on the scales 3^j are summable. -/
def H1 : Prop := Summable (fun j : ℕ ↦ (r 4 (3 ^ j) : ℝ) / (3 : ℝ) ^ j)

/-- Tripling: [1, 3M] is three translates of [1, M], so r_4(3M) ≤ 3 r_4(M). -/
def H2 : Prop := ∀ M : ℕ, r 4 (3 * M) ≤ 3 * r 4 M

/-- Olivier's theorem: a nonnegative nonincreasing summable sequence is o(1/m). -/
lemma olivier {a : ℕ → ℝ} (h0 : ∀ j, 0 ≤ a j) (hanti : Antitone a) (hs : Summable a)
    (ε : ℝ) (hε : 0 < ε) : ∀ᶠ m : ℕ in atTop, (m : ℝ) * a m ≤ ε := by
  obtain ⟨s, hs'⟩ := summable_iff_vanishing_norm.mp hs (ε / 2) (by positivity)
  filter_upwards [eventually_gt_atTop (2 * (s.sup id) + 2)] with m hm
  have hdisj : Disjoint (Finset.Ioc (m / 2) m) s := by
    rw [Finset.disjoint_left]
    intro j hj hjs
    have h1 : j ≤ s.sup id := Finset.le_sup (f := id) hjs
    have h2 := (Finset.mem_Ioc.mp hj).1
    omega
  have hsum := hs' (Finset.Ioc (m / 2) m) hdisj
  rw [Real.norm_eq_abs] at hsum
  have hsum' : ∑ j ∈ Finset.Ioc (m / 2) m, a j < ε / 2 := (le_abs_self _).trans_lt hsum
  have hlow : ((m - m / 2 : ℕ) : ℝ) * a m ≤ ∑ j ∈ Finset.Ioc (m / 2) m, a j := by
    calc ((m - m / 2 : ℕ) : ℝ) * a m = ∑ _j ∈ Finset.Ioc (m / 2) m, a m := by simp
      _ ≤ ∑ j ∈ Finset.Ioc (m / 2) m, a j := by
        apply Finset.sum_le_sum
        intro j hj
        exact hanti (Finset.mem_Ioc.mp hj).2
  have hhalf : (m : ℝ) / 2 ≤ ((m - m / 2 : ℕ) : ℝ) := by
    have h : m ≤ 2 * (m - m / 2) := by omega
    have h' : (m : ℝ) ≤ 2 * ((m - m / 2 : ℕ) : ℝ) := by exact_mod_cast h
    linarith
  have := mul_le_mul_of_nonneg_right hhalf (h0 m)
  linarith

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H1_R3.H2 := by
  intro h1 h2 η hη
  have h0 : ∀ j : ℕ, 0 ≤ (r 4 (3 ^ j) : ℝ) / (3 : ℝ) ^ j := fun j ↦ by positivity
  have hanti : Antitone (fun j : ℕ ↦ (r 4 (3 ^ j) : ℝ) / (3 : ℝ) ^ j) := by
    apply antitone_nat_of_succ_le
    intro j
    have h := h2 (3 ^ j)
    have h' : (r 4 (3 ^ (j + 1)) : ℝ) ≤ 3 * (r 4 (3 ^ j) : ℝ) := by
      rw [pow_succ, mul_comm]
      exact_mod_cast h
    have h3 : (0 : ℝ) < 3 ^ j := by positivity
    have e : (3 : ℝ) ^ (j + 1) = 3 * 3 ^ j := by ring
    show (r 4 (3 ^ (j + 1)) : ℝ) / (3 : ℝ) ^ (j + 1) ≤ (r 4 (3 ^ j) : ℝ) / (3 : ℝ) ^ j
    rw [e, div_le_div_iff₀ (by positivity) h3]
    nlinarith [mul_le_mul_of_nonneg_right h' h3.le]
  filter_upwards [olivier h0 hanti h1 η hη, eventually_gt_atTop 0] with m hm hpos
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hpos
  have h3 : (0 : ℝ) < 3 ^ m := by positivity
  rw [le_div_iff₀ hm0]
  have : (m : ℝ) * (r 4 (3 ^ m) : ℝ) ≤ η * 3 ^ m := by
    have := mul_le_mul_of_nonneg_right hm h3.le
    calc (m : ℝ) * (r 4 (3 ^ m) : ℝ) = (m : ℝ) * ((r 4 (3 ^ m) : ℝ) / (3 : ℝ) ^ m) * 3 ^ m := by
          field_simp
      _ ≤ η * 3 ^ m := this
  linarith

end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H1_R3_H2_R4
