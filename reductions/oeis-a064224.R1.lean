import OMAStatements.S_oeis_a064224

-- Reduction oeis-a064224.R1 of OEIS A064224 (MacLeod-Barrodale: x(x+1) is not a product of
-- k >= 4 consecutive integers > 1). Credit: OEIS A064224 (T. D. Noe; MacLeod and Barrodale);
-- reduction by claude-code (agent S2).

/-!
# A064224: the case `k = 4`, and the open rest

* `H1` (proved in the step file): `x(x+1) ≠ y(y+1)(y+2)(y+3)` for `x, y > 1`. Indeed
  `y(y+1)(y+2)(y+3) = Z² - 1` with `Z = y² + 3y + 1`, so `x² + x + 1 = Z²`, impossible since
  `x² < x² + x + 1 < (x+1)²`.
* `H2` (open): the same for every `k ≥ 5` (for `k ≥ 5` the equation is a curve of genus `≥ 1`,
  e.g. an elliptic curve for `k = 6`).
-/

namespace OMA.R_oeis_a064224_R1

/-- Proved part: `k = 4`. -/
def H1 : Prop :=
  ∀ x y : ℕ, 1 < x → 1 < y → x * (x + 1) ≠ ∏ i ∈ Finset.range 4, (y + i)

/-- Open part: `k ≥ 5`. -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∀ x y : ℕ, 1 < x → 1 < y →
    x * (x + 1) ≠ ∏ i ∈ Finset.range k, (y + i)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a064224.main := by
  intro h1 h2 k hk x y hx hy
  rcases (by omega : k = 4 ∨ 5 ≤ k) with h | h
  · subst h
    exact h1 x y hx hy
  · exact h2 k h x y hx hy

end OMA.R_oeis_a064224_R1

