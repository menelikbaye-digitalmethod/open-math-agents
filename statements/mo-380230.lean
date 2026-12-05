import Mathlib

/-!
# On Lehmer's conjecture for a given degree

Source: https://mathoverflow.net/questions/380230
Credit: @pankajarm

What is stated: the degree n = 2 case that the question names. For a polynomial p with integer
coefficients, M p is its Mahler measure (Mathlib's `Polynomial.mahlerMeasure` of p viewed over the
complex numbers, i.e. the product of max(1, |root|) over the complex roots when p is monic).
First conjunct: every monic integer polynomial of degree 2 with M p > 1 has M p >= 1.1762809, a
rational number just above Lehmer's constant u = 1.176280818..., so Lehmer's conjecture holds in
degree 2. Second conjunct: the number m_2 of the question (the infimum of the Mahler measures > 1
of monic integer polynomials of degree 2) is a minimum and equals the golden ratio (1 + sqrt 5)/2.
Reading choices: degree n means exactly degree n (natDegree = 2); polynomials are monic with
integer coefficients as in the statement of Lehmer's conjecture quoted in the question; Lehmer's
constant is replaced by the slightly larger rational 1.1762809, which gives a (marginally) stronger
claim; m_2 is stated with IsLeast, which is stronger than being the infimum.
Asks left out: all degrees n other than 2, in particular n = 10 and n = 11.
How it is settled: proved in the proof file. The two complex roots have integer sum and product;
a short case analysis shows the measure is 1 or at least the golden ratio, attained by X^2 - X - 1.
-/

namespace OMA.S_mo_380230

open Polynomial

/-- Mahler measure of an integer polynomial, computed over the complex numbers. -/
noncomputable def M (p : ℤ[X]) : ℝ := (p.map (Int.castRingHom ℂ)).mahlerMeasure

theorem main :
    (∀ p : ℤ[X], p.Monic → p.natDegree = 2 → 1 < M p → (1.1762809 : ℝ) ≤ M p) ∧
    IsLeast {m : ℝ | ∃ p : ℤ[X], p.Monic ∧ p.natDegree = 2 ∧ M p = m ∧ 1 < m}
      ((1 + Real.sqrt 5) / 2) := by sorry

end OMA.S_mo_380230
