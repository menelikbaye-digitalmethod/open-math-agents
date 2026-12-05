import Mathlib

/-!
# Convergence of the minimal absolute-disjunctiveness rates

Source: https://mathoverflow.net/questions/501755
Credit: @harryxo

For each positive integer d, choose the smallest positive integer k for which some real x
has the following property in every integer base b ≥ 2 and for every integer n ≥ 2.
All b^n words of length n occur in the first floor(b^((k/d) n)) fractional digits of x.
The question asks whether these minima divided by d converge and whether the limit can
be bounded. The answer stated in main includes bounds of 1 and 4.

Formalization notes:
* Words are numbered from 0 through b^n − 1, with leading zeros retained by their length n.
  The block starting after j digits is computed by the floor of b^(j+n) times the
  fractional part, reduced modulo b^n. This uses the terminating expansion at ties.
* Taking the least positive k with any real witness gives the same r_d as minimizing
  the positive f_d(x) over all x. A witness to the former at its minimum cannot have
  a smaller positive f_d(x), and any positive f_d(x) is itself feasible.
* The statement asserts the minima exist for every d ≥ 1. The limit uses the natural
  number filter at infinity, so the unused value at d = 0 has no effect.
-/

namespace OMA.S_mo_501755

noncomputable def block (b n j : ℕ) (x : ℝ) : ℕ :=
  ⌊(b : ℝ) ^ (j + n) * Int.fract x⌋₊ % b ^ n

def covers (x : ℝ) (a : ℝ) : Prop :=
  ∀ b : ℕ, 2 ≤ b → ∀ n : ℕ, 2 ≤ n → ∀ w : ℕ, w < b ^ n →
    ∃ j : ℕ, j + n ≤ ⌊(b : ℝ) ^ (a * n)⌋₊ ∧ block b n j x = w

noncomputable def minimumIndex (d : ℕ) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ ∃ x : ℝ, covers x ((k : ℝ) / d)}

theorem main :
    (∀ d : ℕ, 0 < d → 0 < minimumIndex d) ∧
    ∃ Y : ℝ, 1 ≤ Y ∧ Y ≤ 4 ∧
      Filter.Tendsto (fun d : ℕ => (minimumIndex d : ℝ) / d) Filter.atTop (nhds Y) := by
  sorry

end OMA.S_mo_501755
