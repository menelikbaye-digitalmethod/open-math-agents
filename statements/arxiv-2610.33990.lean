import Mathlib

namespace OMA.S_arxiv_2610_33990

private abbrev Tuple := Fin 6 → ℤ

private def weight : Fin 6 → ℕ := ![2, 2, 3, 3, 4, 6]

private def supportGcd (x : Tuple) : ℕ :=
  (Finset.univ.filter fun i => x i ≠ 0).gcd weight

/-- Section 2.2 normalizes by the effective weights, then fixes the
sign of the first nonzero coordinate of odd effective weight. -/
private def canonical (x : Tuple) : Prop :=
  let e (i : Fin 6) := weight i / supportGcd x
  (∀ p : ℕ, p.Prime → ∃ i : Fin 6, ¬ (p : ℤ) ^ e i ∣ x i) ∧
    ∀ i : Fin 6, x i ≠ 0 → Odd (e i) →
      (∀ j < i, x j = 0 ∨ Even (e j)) → 0 < x i

private def liesOnModuliSpace (x : Fin 6 → ℚ) : Prop :=
  let a := x 0
  let b := x 1
  let c := x 2
  let d := x 3
  let e := x 4
  let f := x 5
  f ^ 2 = a ^ 3 * b ^ 3 / 108 - a ^ 3 * c ^ 2 / 18 - a * b ^ 2 * d ^ 2 / 24 -
    c * d ^ 3 / 6 + a * c * d * e / 2 + b * d ^ 2 * e / 4 - a * b * e ^ 2 / 4 - e ^ 3 / 2 ∧
  b ^ 3 / 8 + a ^ 2 * b / 384 - 3 * c ^ 2 / 4 + 3 * b * e / 16 + d ^ 2 / 256 -
    3 * c * d / 16 - a * e / 64 + f / 8 ≠ 0

/-- A rational point on the conic equivalent to splitting the
quaternion algebra with parameters `a` and `b`. -/
private def splits (a b : ℚ) : Prop :=
  ∃ u v w : ℚ, (u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0) ∧ u ^ 2 = a * v ^ 2 + b * w ^ 2

/-- Combine Table 1 with the descent criteria of Theorem 3.3 and
Proposition 3.5. All special strata other than the open `L₂` stratum
are fine. Their equations imply `ξ₀ = 0` or `ξ₂ = ξ₃ = 0`. -/
private def isFine (x : Fin 6 → ℚ) : Prop :=
  let a := x 0
  let b := x 1
  let c := x 2
  let d := x 3
  let e := x 4
  let f := x 5
  let minor := a ^ 2 * b / 3 + a * e - d ^ 2
  if a = 0 ∨ (c = 0 ∧ d = 0) then True
  else if f = 0 ∧ minor = 0 then splits (-2 * a) (2 * (a * b - 3 * e))
  else minor = 0 ∨ splits (-minor) (-2 * a)

private def boundedPoints (B : ℝ) : Set Tuple :=
  {x | canonical x ∧ liesOnModuliSpace (fun i => (x i : ℚ)) ∧
    ∀ i : Fin 6, |(x i : ℝ)| ≤ B ^ weight i}

private noncomputable def fineProportion (B : ℝ) : ℝ :=
  let points := boundedPoints B
  let fine := points ∩ {x | isFine (fun i => (x i : ℚ))}
  (fine.ncard : ℝ) / (points.ncard : ℝ)

/-- Shaska, arXiv:2610.33990, Conjecture 4.5
(https://arxiv.org/html/2610.33990).
The proportion of fine rational moduli points of cubic maps of weighted
height at most `B` has order `(log B)^(-1/2)`, with positive upper and
lower comparison constants. This order bound also gives the stated limit. -/
theorem main :
    ∃ c C B₀ : ℝ, 0 < c ∧ 0 < C ∧ 1 < B₀ ∧ ∀ B : ℝ, B₀ ≤ B →
      c / Real.sqrt (Real.log B) ≤ fineProportion B ∧
        fineProportion B ≤ C / Real.sqrt (Real.log B) := by
  sorry

end OMA.S_arxiv_2610_33990
