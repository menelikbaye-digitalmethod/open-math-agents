import Mathlib

/-!
# Four-element Sidon sets that do not extend to a perfect difference set (moduli up to 133)

Source: *Size-4 Counterexamples to the Sidon-Extension Conjecture*, arXiv:2604.25214.
https://arxiv.org/abs/2604.25214

Erdős asked whether every finite Sidon set of natural numbers is contained in a perfect
difference set modulo some positive integer (Erdős Problem 707). The conjecture is false
(Hall 1947; Alexeev and Mixon, arXiv:2510.19804, with five-element counterexamples), and the
question is the smallest size of a Sidon set that does not extend. The paper exhibits the two
Sidon sets `A = {0, 1, 3, 11}` and `B = {0, 1, 4, 11}` and proves, unconditionally and by
exhaustive search, that neither of them extends to a perfect difference set for any modulus
`v ≤ 133`. This file states that unconditional result; the paper's claim for all larger moduli
(the open part) is not stated here.

## Encoding

A perfect difference set modulo `n` is a set `D ⊆ ℕ` such that `(a, b) ↦ a - b` (computed in
`ZMod n`) is a bijection from the ordered pairs of distinct elements of `D` onto the nonzero
residues modulo `n`. This is the definition `IsPerfectDifferenceSet` used for Erdős Problem 707
in google-deepmind/formal-conjectures (`FormalConjecturesForMathlib/Data/ZMod/PerfectDifferenceSet`),
copied here so that the file depends on Mathlib only. As there, a set `A` extends to a perfect
difference set modulo `n` when `A ⊆ D` for such a `D`, and the modulus is positive.
-/

namespace OMA.S_arxiv_2604_25214

/-- `D` is a perfect difference set modulo `n`. -/
def IsPerfectDifferenceSet (D : Set ℕ) (n : ℕ) : Prop :=
  D.offDiag.BijOn (fun p : ℕ × ℕ => ((p.1 : ZMod n) - (p.2 : ZMod n))) {x : ZMod n | x ≠ 0}

/-- arXiv:2604.25214: neither `{0, 1, 3, 11}` nor `{0, 1, 4, 11}` is contained in a perfect
difference set modulo any `v` with `0 < v ≤ 133`. -/
theorem main :
    ∀ A ∈ ({{0, 1, 3, 11}, {0, 1, 4, 11}} : Set (Set ℕ)),
      ∀ (D : Set ℕ) (v : ℕ), 0 < v → v ≤ 133 → A ⊆ D → ¬ IsPerfectDifferenceSet D v := by
  sorry

end OMA.S_arxiv_2604_25214
