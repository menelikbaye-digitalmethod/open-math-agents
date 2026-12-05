import OMAReductions.R_Erdos50_erdos_50_R2
import Mathlib

-- Reduction Erdos50.erdos_50.R2.H2.R2 of step Erdos50.erdos_50.R2.H2
-- Credit: @DataCraftsmanAU

/-!
# The small denominators are totient ratios, so the rational case starts at denominator four

The step handles the rational interior points of the open unit interval that are not a totient
ratio, and concludes that the density function of the totient ratio has no positive derivative
there. Every attack has to use the arithmetic of which rationals ARE totient ratios, and that
arithmetic is sharpest at the bottom of the denominator range.

Write the point as a rational in lowest terms, so its denominator is taken in coprime form. Then:

* denominator one is impossible, because no integer lies strictly between zero and one;
* denominator two forces the point to be one half, and one half is the ratio at two;
* denominator three forces one third or two thirds, and these are the ratios at six and at three.

So a rational non-totient-ratio in the open unit interval has denominator at least four, and that
is finite arithmetic with no analysis in it. The first leaf here is exactly that statement, which
makes the small-denominator half of this node empty; the second leaf is the step for what is left,
and it is handed the extra fact that the denominator is at least four.

The cut is orthogonal to the merged first leaf-set at this node, which splits the same step at
one half: that one proves the 2-adic obstruction that a denominator divisible by four is never a
totient ratio, this one proves the small denominators always are, which is the other end of the
same range.
-/

namespace OMA.R_Erdos50_erdos_50_R2_H2_R2

/-- Every rational strictly between zero and one whose denominator in lowest terms is at most
three is a totient ratio: the surviving denominators are two and three, witnessed by two, six
and three. -/
def H1 : Prop := ∀ q : ℚ, 0 < (q : ℝ) → (q : ℝ) < 1 → q.den ≤ 3 →
  ∃ d : ℕ, 0 < d ∧ (q : ℝ) = (d.totient : ℝ) / d

/-- The step, restricted to the rationals that survive the small-denominator sieve: the rational
point comes with the fact that its denominator in lowest terms is at least four. -/
def H2 : Prop := ∀ f : ℝ → ℝ,
  (∀ c ∈ Set.Icc (0 : ℝ) 1, {n : ℕ | (Nat.totient n : ℝ) < c * n}.HasDensity (f c)) →
    ∀ x ∈ Set.Ioo (0 : ℝ) 1, (¬∃ d : ℕ, 0 < d ∧ x = (d.totient : ℝ) / d) →
      (∀ q : ℚ, (q : ℝ) = x → 4 ≤ q.den) →
      (∃ C > (0 : ℝ), ∃ δ > 0, ∀ h : ℝ, 0 < h → h < δ → ∀ D : Finset ℕ,
        (∀ d ∈ D, 0 < d) → (∀ d ∈ D, ∏ p ∈ d.primeFactors, p = d) →
        (∀ d ∈ D, ∀ p ∈ d.primeFactors, h * (p : ℝ) < 1) →
        (∀ d ∈ D, |(d.totient : ℝ) / d - x| ≤ h) →
        (∑ d ∈ D, (d : ℝ)⁻¹) ≤ C * h * (1 + Real.log h⁻¹)) →
      ¬∃ y > 0, HasDerivWithinAt f y (Set.Icc 0 1) x

theorem main : H1 → H2 → OMA.R_Erdos50_erdos_50_R2.H2 := by
  intro h1 h2 f hf x hx hnot hrat hB
  -- The hypothesis says only that x is not irrational, which is a double negation of the
  -- existence of a rational witness, so the witness comes out by classical elimination.
  obtain ⟨q, hq⟩ := Classical.byContradiction hrat
  rcases Nat.lt_or_ge q.den 4 with hden | hden
  · obtain ⟨d, hd0, heq⟩ :=
      h1 q (by rw [hq]; exact hx.1) (by rw [hq]; exact hx.2) (Nat.lt_succ_iff.mp hden)
    -- the branch is empty: the hypothesis that x is not a totient ratio has just been contradicted
    exact (hnot ⟨d, hd0, hq.symm.trans heq⟩).elim
  · refine h2 f hf x hx hnot ?_ hB
    intro r hr
    have hrq : r = q := Rat.cast_inj.mp (hr.trans hq.symm)
    subst hrq
    exact hden

end OMA.R_Erdos50_erdos_50_R2_H2_R2
