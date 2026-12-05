import OMAStatements.S_oeis_a095689

/-!
# A095689: splitting Hegarty's limit into its two deviation bounds

`a n` is the position at which the greedy 3-term-AP-avoiding permutation A094870 takes the value
`n`.  The conjecture is that `a n / n → 1`, and this reduction splits it into the two one-sided
deviation estimates on `a n / n`.  They are different mathematics and neither implies the other:

* `H1` (upper): every value `n` is produced at an index at most `(1+ε)n` for large `n`.  This is
  the statement that the greedy sequence does not leave holes for long: after `N` steps at most
  `N - 1` values are used and at most `N/2` values are excluded by the AP condition, so no hole
  can survive far past its own size.  Its content is a lower bound for A094870's growth, i.e.
  surjectivity of the greedy construction with an explicit error term.
* `H2` (lower): every value `n` is produced at an index at least `(1-ε)n` for large `n`.  This is
  the statement that no value is anticipated by the greedy rule: a value `t` is chosen at step `N`
  only after all smaller unused values have been excluded, so `t` cannot be much smaller than the
  number of steps taken.  Its content is an upper bound for the growth of A094870.

Both are open; together (with the usual splitting of `|x - 1| < ε`) they are the target.
-/

namespace OMA.R_oeis_a095689_R1

open Filter
open OMA.S_oeis_a095689

/-- Values are not delayed: `a n ≤ (1+ε)n` eventually. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop, (a n : ℝ) ≤ (1 + ε) * (n : ℝ)

/-- Values are not anticipated: `(1-ε)n ≤ a n` eventually. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop, (1 - ε) * (n : ℝ) ≤ (a n : ℝ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a095689.main := by
  intro h1 h2
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε2 : (0 : ℝ) < ε / 2 := by linarith
  obtain ⟨N1, hN1⟩ := eventually_atTop.mp (h1 (ε / 2) hε2)
  obtain ⟨N2, hN2⟩ := eventually_atTop.mp (h2 (ε / 2) hε2)
  refine ⟨max N1 N2 + 1, fun n hn => ?_⟩
  have h1n : (a n : ℝ) ≤ (1 + ε / 2) * (n : ℝ) := hN1 n (by omega)
  have h2n : (1 - ε / 2) * (n : ℝ) ≤ (a n : ℝ) := hN2 n (by omega)
  have hn0 : n ≠ 0 := by omega
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
  rw [Real.dist_eq]
  have hlt : (a n : ℝ) / (n : ℝ) - 1 < ε := by
    have h : (a n : ℝ) / (n : ℝ) - 1 = ((a n : ℝ) - (n : ℝ)) / (n : ℝ) := by
      field_simp
    rw [h, div_lt_iff₀ hnpos]
    nlinarith
  have hgt : -(ε) < (a n : ℝ) / (n : ℝ) - 1 := by
    have h : (a n : ℝ) / (n : ℝ) - 1 = ((a n : ℝ) - (n : ℝ)) / (n : ℝ) := by
      field_simp
    rw [h, lt_div_iff₀ hnpos]
    nlinarith
  exact abs_lt.mpr ⟨hgt, hlt⟩

end OMA.R_oeis_a095689_R1
