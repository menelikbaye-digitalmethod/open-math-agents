import Mathlib

/-!
# Unconditional radical bounds for polynomial values

Source: https://mathoverflow.net/questions/210824
Credit: @romechenko

The general bound follows from Győry and Yu's lower bound for the
greatest prime factor of a polynomial value, as quoted in (1.3) of
https://arxiv.org/pdf/2504.15971v3. The second bound is Theorem 1.3
of that paper by Cuevas Barrientos and Pasten. The latter applies to
quadratics with distinct roots and to the indicated cubics.
-/

namespace OMA.S_mo_210824

open Polynomial

def rad (m : ℤ) : ℕ :=
  ∏ p ∈ m.natAbs.primeFactors, p

noncomputable def logStar : ℕ → ℝ → ℝ
  | 0, x => x
  | k + 1, x => max 1 (Real.log (logStar k x))

def DistinctRoots (f : ℤ[X]) : Prop :=
  (f.map (Int.castRingHom ℂ)).Separable

def SpecialForm (f : ℤ[X]) : Prop :=
  (f.natDegree = 2 ∧ DistinctRoots f) ∨
    ∃ a b c : ℤ, a ≠ 0 ∧ c ≠ 0 ∧ f = (C a * X + C b) ^ 3 + C c

theorem main :
    (∀ f : ℤ[X], 2 ≤ f.natDegree → DistinctRoots f →
      ∃ (c : ℝ) (N : ℕ), 0 < c ∧
        ∀ n : ℤ, N ≤ n.natAbs → f.eval n ≠ 0 →
          c * (logStar 2 n.natAbs * logStar 3 n.natAbs / logStar 4 n.natAbs) ≤
            (rad (f.eval n) : ℝ)) ∧
    (∀ f : ℤ[X], SpecialForm f →
      ∃ (c : ℝ) (N : ℕ), 0 < c ∧
        ∀ n : ℤ, N ≤ n.natAbs → f.eval n ≠ 0 →
          Real.exp (c * (logStar 2 n.natAbs) ^ 2 / logStar 3 n.natAbs) ≤
            (rad (f.eval n) : ℝ)) := by
  sorry

end OMA.S_mo_210824
