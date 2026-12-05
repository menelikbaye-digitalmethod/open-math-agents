import Mathlib

/-!
# A symmetric formula for the wolf–rabbit generating function

Robert Kwolek asks for a formula in which the symmetry of the three integer
arguments is visible. He also reports numerical evidence of symmetry for real
arguments. We test that observation by substituting real exponents into his
displayed infinite sum, using its explicit finite product for each term.

Source: https://mathoverflow.net/questions/513670
Credit: @vaedprasad
-/

namespace OMA.S_mo_513670

/-- The generating function E[q^(sH)] from conditioning on the first wolf.
All remaining rabbits escape that wolf with probability q^r. A successful
hunt removes one rabbit and contributes a factor q^s to the expectation. -/
def huntingGF (q : ℝ) : ℕ → ℕ → ℕ → ℝ
  | 0, _, _ => 1
  | _ + 1, 0, _ => 1
  | w + 1, r + 1, s =>
      q ^ (r + 1) * huntingGF q w (r + 1) s +
      (1 - q ^ (r + 1)) * q ^ s * huntingGF q w r s

/-- The Gaussian binomial coefficient, evaluated by the q-Pascal recurrence. -/
def chooseQ (q : ℝ) : ℕ → ℕ → ℝ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | n + 1, k + 1 => chooseQ q n k + q ^ (k + 1) * chooseQ q n (k + 1)

/-- The factor (-1)^j q^(j choose 2) times the square of (q;q)_j. -/
def weight (q : ℝ) (j : ℕ) : ℝ :=
  ∏ i ∈ Finset.range j, (-(q ^ i)) * (1 - q ^ (i + 1)) ^ 2

/-- Each of the three population parameters enters through the same factor. -/
def tailT (q : ℝ) (w r s j : ℕ) : ℝ :=
  weight q j * chooseQ q w j * chooseQ q r j * chooseQ q s j

/-- The h-th term in the source's infinite sum with real exponents. -/
noncomputable def realProductTerm (q w r s : ℝ) (h : ℕ) : ℝ :=
  q ^ ((w - h) * (r - h) + s * h) *
    ∏ i ∈ Finset.range h, (1 - q ^ (w - i)) * (1 - q ^ (r - i)) / (1 - q ^ (i + 1))

noncomputable def realGenerating (q w r s : ℝ) : ℝ := ∑' h, realProductTerm q w r s h

/-- A symmetric finite sum on the count domain, and a convergent counterexample
to permutation symmetry for the literal real-exponent series. -/
theorem main :
    (∀ (q : ℝ), 0 ≤ q → q ≤ 1 → ∀ w r s : ℕ,
      huntingGF q w r s =
        ∑ j ∈ Finset.range (min w (min r s) + 1), tailT q w r s j) ∧
    Summable (realProductTerm (1 / 16) 1 (1 / 2) (1 / 2)) ∧
    Summable (realProductTerm (1 / 16) (1 / 2) (1 / 2) 1) ∧
    realGenerating (1 / 16) 1 (1 / 2) (1 / 2) <
      realGenerating (1 / 16) (1 / 2) (1 / 2) 1 := by
  sorry

end OMA.S_mo_513670
