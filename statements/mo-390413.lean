import Mathlib

/-!
# The number of pairings of `1, ..., 2m` with pairwise distinct differences is odd
The question considers `T(2m)`, the number of ways to split `{1, 2, ..., 2m}` into `m` pairs such
that no two pairs `(a, b)` and `(c, d)` satisfy `|a - b| = |c - d|`, and observes that `T(2m)` is
odd: reflecting every element `a ↦ 2m + 1 - a` is an involution on these pairings whose only fixed
point is `{(1, 2m), (2, 2m - 1), ..., (m, m + 1)}`. This file formalizes exactly that stated
claim: for every `m`, the number of sets `M` of unordered pairs of distinct elements of
`Fin (2 * m)` such that every element lies in exactly one pair of `M` and distinct pairs of `M`
have distinct differences `|a - b|`, is odd. It does not compute `T(2m)`.

Source: https://mathoverflow.net/questions/390413

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_390413

/-- The difference `|a - b|` of an unordered pair `{a, b}` in `Fin n`. -/
def pairDiff (n : ℕ) : Sym2 (Fin n) → ℕ :=
  Sym2.lift ⟨fun a b => ((a : ℤ) - (b : ℤ)).natAbs, fun a b => by
    show ((a : ℤ) - (b : ℤ)).natAbs = ((b : ℤ) - (a : ℤ)).natAbs
    omega⟩

/-- `M` is a perfect pairing of `Fin n` (every element in exactly one pair, pairs of two distinct
elements) in which distinct pairs have distinct differences. -/
def IsDistinctDiffPairing (n : ℕ) (M : Finset (Sym2 (Fin n))) : Prop :=
  (∀ p ∈ M, ¬ p.IsDiag) ∧ (∀ x : Fin n, ∃! p, p ∈ M ∧ x ∈ p) ∧
    ∀ p ∈ M, ∀ q ∈ M, p ≠ q → pairDiff n p ≠ pairDiff n q

open Classical in
/-- The number `T(2m)` of such pairings of `{1, ..., 2m}`. -/
noncomputable def T (m : ℕ) : ℕ :=
  (Finset.univ.filter (fun M : Finset (Sym2 (Fin (2 * m))) => IsDistinctDiffPairing (2 * m) M)).card

theorem main : ∀ m : ℕ, Odd (T m) := by sorry

end OMA.S_mo_390413
