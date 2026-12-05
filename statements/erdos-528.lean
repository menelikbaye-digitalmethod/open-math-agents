import Mathlib

/-!
# Erdős Problem 528

Source: https://www.erdosproblems.com/528 ([Er61, p.254])
Credit: @ThomasRbr

## The problem

Let f(n, k) count the number of self-avoiding walks of n steps (beginning at the origin) in ℤ^k
(walks which do not intersect themselves). Determine C_k = lim_{n → ∞} f(n, k)^(1/n).

The source page records: Hammersley and Morton [HM54] showed that this limit exists, and it is
trivial that k ≤ C_k ≤ 2k - 1. Kesten [Ke63] proved C_k = 2k - 1 - 1/(2k) + O(1/k^2), and more
precise asymptotics are given by Clisby, Liang and Slade [CLS07]. Conway and Guttmann [CG93] showed
C_2 ≥ 2.62 and Alm [Al93] showed C_2 ≤ 2.696. Jacobsen, Scullard and Guttmann [JSG16] computed
C_2 = 2.6381585303279… (a numerical estimate, not stated below). C_k is the connective constant.

## Formalization notes

* A walk of n steps is a map `w : Fin (n + 1) → (Fin k → ℤ)` listing its n + 1 vertices, with
  `w 0 = 0` (it begins at the origin) and consecutive vertices at ℓ¹-distance 1, i.e. differing by
  ±1 in exactly one coordinate (a nearest-neighbour step of the lattice ℤ^k). It is
  self-avoiding when `w` is injective (no vertex is visited twice).
* `f n k` is the number of such walks, as `Set.ncard`. The set is finite (each of the n steps has
  2k choices, so there are at most (2k)^n walks), so `ncard` is the true count and not the junk
  value 0 of an infinite set. A brute-force count with this exact definition reproduces
  f(n, 2) = 1, 4, 12, 36, 100, 284, 780, 2172, 5916, 16268 for n = 0, …, 9 (OEIS A001411) and
  f(n, 3) = 1, 6, 30, 150, 726, 3534, 16926 for n = 0, …, 6 (OEIS A001412).
* `C k` is defined with `limUnder`; `main` asserts that the limit actually exists for every k ≥ 1
  (Hammersley–Morton), so `C k` is the genuine limit there and not a junk value. The case k = 0
  (the one-point lattice, with no walk of positive length) is excluded, as in the source.
* The source asks to determine C_k, an open-ended question (no closed form is known). As for other
  open-ended problems, `main` states the results recorded by the source: existence of the limit,
  the trivial bounds k ≤ C_k ≤ 2k - 1, Kesten's asymptotic C_k = 2k - 1 - 1/(2k) + O(1/k^2) as
  k → ∞ (as `=O[atTop]`), and the bounds 2.62 ≤ C_2 ≤ 2.696. Real powers are `Real.rpow`.
-/

namespace OMA.S_erdos_528

open Filter Asymptotics
open scoped Topology

/-- `w` is a self-avoiding walk of `n` steps in ℤ^k starting at the origin. -/
def IsSelfAvoidingWalk (n k : ℕ) (w : Fin (n + 1) → (Fin k → ℤ)) : Prop :=
  w 0 = 0 ∧ (∀ i : Fin n, ∑ j, |w i.succ j - w i.castSucc j| = 1) ∧ Function.Injective w

/-- f(n, k): the number of self-avoiding walks of `n` steps in ℤ^k starting at the origin. -/
noncomputable def f (n k : ℕ) : ℕ :=
  Set.ncard {w : Fin (n + 1) → (Fin k → ℤ) | IsSelfAvoidingWalk n k w}

/-- The connective constant C_k = lim f(n, k)^(1/n). -/
noncomputable def C (k : ℕ) : ℝ :=
  limUnder atTop (fun n : ℕ => (f n k : ℝ) ^ (1 / (n : ℝ)))

theorem main :
    (∀ k : ℕ, 1 ≤ k →
      Tendsto (fun n : ℕ => (f n k : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 (C k))) ∧
    (∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ C k ∧ C k ≤ 2 * k - 1) ∧
    ((fun k : ℕ => C k - (2 * k - 1 - 1 / (2 * k))) =O[atTop]
      (fun k : ℕ => 1 / (k : ℝ) ^ 2)) ∧
    (2.62 ≤ C 2 ∧ C 2 ≤ 2.696) := by
  sorry

end OMA.S_erdos_528
