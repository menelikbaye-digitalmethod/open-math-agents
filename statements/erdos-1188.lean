import Mathlib.Data.Int.ModEq
import Mathlib.Data.Set.Card
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Erdős Problem 1188

Source: https://www.erdosproblems.com/1188 ([Er80, p.95])
Credit: @ThomasRbr

## The problem

Call a set of distinct integers 1 < n_1 < ⋯ < n_k with associated congruence classes a_i (mod n_i)
a distinct covering system if every integer satisfies at least one of these congruences. A minimal
distinct covering system is one such that no proper subset forms a covering system. Let F(x) count
the number of minimal distinct covering systems with all moduli in [1, x]. Estimate F(x).

The source page records: it follows from Hough's solution [Ho15] of Problem 2 that F(x) → ∞
(a lower bound F(x) ≫ log x is elementary, as observed by van Doorn). The construction of Balister,
Bollobás, Morris, Sahasrabudhe and Tiba [BBMST24] implies F(x) ≥ exp((log x)^(3 - o(1))). The
trivial upper bound is F(x) ≤ exp(O(x log x)).

## Formalization notes

* A system is a finite set `S` of pairs (n, a): modulus n and residue a, normalised by
  0 ≤ a < n so that each congruence class is represented once. The moduli are distinct
  (`Set.InjOn Prod.fst`), satisfy 1 < n (as in the source, so the trivial modulus 1 is excluded),
  and lie in [1, x], i.e. 2 ≤ n ≤ x.
* `S` covers when every integer z satisfies z ≡ a (mod n) for some (n, a) ∈ S. It is minimal when
  it covers and no proper subset (`T ⊂ S`) covers.
* `F x` is the number of such systems, as `Set.ncard`. The set is finite (its members are subsets of
  the finite set of pairs (n, a) with 2 ≤ n ≤ x and a < n), so `ncard` is the true count.
  An exhaustive computer count with this definition (working modulo lcm(2, …, 12) = 27720) gives
  F(x) = 0 for x ≤ 11 (there is no distinct covering system at all with moduli ≤ 11) and
  F(12) = 24, the classical example 0 mod 2, 0 mod 3, 1 mod 4, 5 mod 6, 7 mod 12 being one of them,
  as expected since 12 is the least possible largest modulus of a distinct covering system.
* The source asks to estimate F(x), an open-ended question. As for other open-ended problems,
  `main` states the recorded results: F(x) → ∞; the BBMST lower bound, read as
  exp((log x)^(3 - ε)) ≤ F(x) for every ε > 0 and all sufficiently large x; and the trivial upper
  bound F(x) ≤ exp(C x log x) for some constant C and all sufficiently large x. Here x ranges over
  ℕ (the count only depends on ⌊x⌋), `Real.log` is the natural logarithm and real powers are
  `Real.rpow`.
-/

namespace OMA.S_erdos_1188

open Filter

/-- Every integer satisfies one of the congruences z ≡ a (mod n), (n, a) ∈ S. -/
def Covers (S : Finset (ℕ × ℕ)) : Prop :=
  ∀ z : ℤ, ∃ p ∈ S, z ≡ (p.2 : ℤ) [ZMOD (p.1 : ℤ)]

/-- `S` is a distinct system with moduli in [2, x] and normalised residues. -/
def IsDistinctSystem (x : ℕ) (S : Finset (ℕ × ℕ)) : Prop :=
  (∀ p ∈ S, 2 ≤ p.1 ∧ p.1 ≤ x ∧ p.2 < p.1) ∧ Set.InjOn Prod.fst (S : Set (ℕ × ℕ))

/-- `S` is a minimal covering system: it covers, and no proper subset covers. -/
def IsMinimalCovering (S : Finset (ℕ × ℕ)) : Prop :=
  Covers S ∧ ∀ T : Finset (ℕ × ℕ), T ⊂ S → ¬ Covers T

/-- F(x): the number of minimal distinct covering systems with all moduli in [1, x]. -/
noncomputable def F (x : ℕ) : ℕ :=
  Set.ncard {S : Finset (ℕ × ℕ) | IsDistinctSystem x S ∧ IsMinimalCovering S}

theorem main :
    Tendsto (fun x : ℕ => (F x : ℝ)) atTop atTop ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℕ in atTop,
      Real.exp (Real.log x ^ (3 - ε)) ≤ (F x : ℝ)) ∧
    (∃ C : ℝ, ∀ᶠ x : ℕ in atTop, (F x : ℝ) ≤ Real.exp (C * x * Real.log x)) := by
  sorry

end OMA.S_erdos_1188
