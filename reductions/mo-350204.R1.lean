import OMAStatements.S_mo_350204

-- Reduction mo-350204.R1 of mo-350204: the cases k = 1 and k = 3 proved, leaving k = 5, k = 7 and odd k ≥ 9
-- Credit: @darbybailey
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Positive rationals as `(a^k + b^k) / (c^k + d^k)`: the cases `k = 1` and `k = 3`

The statement says: for every odd `k` and every positive rational `q` there are positive rationals
`a b c d` with `q = (a^k + b^k) / (c^k + d^k)`.

This file proves the two cases the question calls known or probable:

* `k = 1`: `q = (q + q) / (1 + 1)`.
* `k = 3`: for a rational `r` with `1/2 < r < 2`,
  `r = ((r+1)^3 + (2r-1)^3) / ((r+1)^3 + (2-r)^3)`, and all four bases are positive.
  For a general positive rational `q` there is a positive rational `t` with `1/2 < q t^3 < 2`
  (a rational cube lies between any two positive rationals), and with `r = q t^3`
  `q = ((r+1)^3 + (2r-1)^3) / ((t(r+1))^3 + (t(2-r))^3)`.

What remains is stated as the question asks it: `k = 5` (`H1`), `k = 7` (`H2`), and every odd
`k ≥ 9` (`H3`).

Source of the question: https://mathoverflow.net/questions/350204
-/

namespace OMA.R_mo_350204_R1

/-- The case `k = 5`. -/
def H1 : Prop :=
  ∀ q : ℚ, 0 < q →
    ∃ a b c d : ℚ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ q = (a ^ 5 + b ^ 5) / (c ^ 5 + d ^ 5)

/-- The case `k = 7`. -/
def H2 : Prop :=
  ∀ q : ℚ, 0 < q →
    ∃ a b c d : ℚ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ q = (a ^ 7 + b ^ 7) / (c ^ 7 + d ^ 7)

/-- The cases of odd `k ≥ 9`. -/
def H3 : Prop :=
  ∀ k : ℕ, Odd k → 9 ≤ k → ∀ q : ℚ, 0 < q →
    ∃ a b c d : ℚ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ q = (a ^ k + b ^ k) / (c ^ k + d ^ k)

/-- The case `k = 3`: every positive rational is a quotient of two sums of two positive rational cubes. -/
theorem cubes (q : ℚ) (hq : 0 < q) :
    ∃ a b c d : ℚ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ q = (a ^ 3 + b ^ 3) / (c ^ 3 + d ^ 3) := by
  have h2q : (0 : ℚ) < 2 * q := by positivity
  have hlt : 1 / (2 * q) < 2 / q := by
    have e1 : 1 / (2 * q) = (1 / 2) * (1 / q) := by field_simp
    have e2 : 2 / q = 2 * (1 / q) := by field_simp
    have hpos : (0 : ℚ) < 1 / q := by positivity
    rw [e1, e2]
    nlinarith
  obtain ⟨t, ht, h1, h2⟩ := exists_rat_pow_btwn (K := ℚ) (n := 3) (by norm_num) hlt
    (by positivity : (0 : ℚ) < 2 / q)
  simp only [Rat.cast_id] at h1 h2
  have ht3 : (0 : ℚ) < t ^ 3 := pow_pos ht 3
  have hr1 : 1 / 2 < q * t ^ 3 := by
    have h := mul_lt_mul_of_pos_left h1 h2q
    have e : 2 * q * (1 / (2 * q)) = 1 := by field_simp
    rw [e] at h
    linarith
  have hr2 : q * t ^ 3 < 2 := by
    have h := mul_lt_mul_of_pos_left h2 hq
    have e : q * (2 / q) = 2 := by field_simp
    rw [e] at h
    linarith
  have ha : 0 < q * t ^ 3 + 1 := by linarith
  have hb : 0 < 2 * (q * t ^ 3) - 1 := by linarith
  have hc : 0 < t * (q * t ^ 3 + 1) := mul_pos ht ha
  have hd : 0 < t * (2 - q * t ^ 3) := mul_pos ht (by linarith)
  refine ⟨q * t ^ 3 + 1, 2 * (q * t ^ 3) - 1, t * (q * t ^ 3 + 1), t * (2 - q * t ^ 3),
    ha, hb, hc, hd, ?_⟩
  have hD : 0 < (t * (q * t ^ 3 + 1)) ^ 3 + (t * (2 - q * t ^ 3)) ^ 3 :=
    add_pos (pow_pos hc 3) (pow_pos hd 3)
  rw [eq_div_iff hD.ne']
  ring

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_350204.main := by
  intro h1 h2 h3 k hk q hq
  have hc : k = 1 ∨ k = 3 ∨ k = 5 ∨ k = 7 ∨ 9 ≤ k := by
    obtain ⟨m, rfl⟩ := hk
    omega
  rcases hc with rfl | rfl | rfl | rfl | h9
  · exact ⟨q, q, 1, 1, hq, hq, one_pos, one_pos, by norm_num⟩
  · exact cubes q hq
  · exact h1 q hq
  · exact h2 q hq
  · exact h3 k hk h9 q hq

end OMA.R_mo_350204_R1
