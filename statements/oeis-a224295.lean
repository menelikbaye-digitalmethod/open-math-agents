import Mathlib

/-!
# OEIS A224295: permutations avoiding 12345 and 12354

Source: https://oeis.org/A224295
Credit: Sudharsan Rajendiran

A224295(n) is the number of permutations of length `n` avoiding the patterns 12345 and 12354.
Sergey Kitaev conjectured (Dec 13 2020) that this is also the number of permutations of length `n`
avoiding the partially ordered pattern `{2>1>5>3, 5>4}`; as restated by Alexander Burstein
(Feb 05 2024), that is the number of permutations of length `n` avoiding the patterns 45123 and
45213 (the two linear extensions of the POP). We state the conjecture in this classical form.

Conventions: offset 0. A permutation `σ` of `Fin n` is identified with its one-line notation
`List.ofFn (fun i => (σ i : ℕ))` (values `0, ..., n-1`). Patterns are written 0-based
(12345 is `[0, 1, 2, 3, 4]`, 12354 is `[0, 1, 2, 4, 3]`, 45123 is `[3, 4, 0, 1, 2]`, 45213 is
`[3, 4, 1, 0, 2]`). A list `w` contains the pattern `π` if some sublist `u` of `w` of the same
length as `π` is order-isomorphic to `π`.
-/

namespace OMA.S_oeis_a224295

/-- `w` avoids the pattern `π`. -/
def Avoids (w π : List ℕ) : Prop :=
  ∀ u : List ℕ, List.Sublist u w → u.length = π.length →
    ¬ ∀ i j : ℕ, i < π.length → j < π.length → (u.getD i 0 < u.getD j 0 ↔ π.getD i 0 < π.getD j 0)

/-- One-line notation of a permutation of `Fin n`. -/
def oneLine {n : ℕ} (σ : Equiv.Perm (Fin n)) : List ℕ := List.ofFn fun i => (σ i : ℕ)

open Classical in
/-- A224295(n): permutations of length `n` avoiding 12345 and 12354. -/
noncomputable def a (n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
    (fun σ => Avoids (oneLine σ) [0, 1, 2, 3, 4] ∧ Avoids (oneLine σ) [0, 1, 2, 4, 3])).card

open Classical in
/-- The number of permutations of length `n` avoiding 45123 and 45213. -/
noncomputable def b (n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
    (fun σ => Avoids (oneLine σ) [3, 4, 0, 1, 2] ∧ Avoids (oneLine σ) [3, 4, 1, 0, 2])).card

/-- Conjecture (Kitaev, restated by Burstein): the two counts agree for every `n`. -/
theorem main : ∀ n : ℕ, a n = b n := by
  sorry

end OMA.S_oeis_a224295
