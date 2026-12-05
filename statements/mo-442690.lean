import Mathlib

/-!
# A counting problem on the lattice: the first values for d = 2
In the lattice `Z^d` start with `S_0 = {0}`. At step `i ≥ 1`, for each point `p ∈ S_{i-1}` one
chooses a single neighbour `q` of `p` and adds `q` to `S_{i-1}`, which gives `S_i`. Let
`a_i = max |S_i|` over all possible choices. The question asks for a closed form of `a_i`
and notes that `a_1 = 2, a_2 = 4, a_3 = 8, a_4 = 16` for any `d ≥ 2`. This file formalizes the
case `d = 2` of this remark: `Reach i S` says that `S` is a possible `S_i`, and the statement says
that for `i = 1, 2, 3, 4` the maximal size of a reachable `S_i` is attained and equals `2^i`.
The question about a closed form of `a_i` for general `i` is not formalized.

Source: https://mathoverflow.net/questions/442690

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_442690

/-- `q` is a lattice neighbour of `p` in `Z^2` (distance one in the taxicab metric). -/
def Adj (p q : ℤ × ℤ) : Prop := |q.1 - p.1| + |q.2 - p.2| = 1

/-- `Reach i S`: `S` is a possible set `S_i` of the growth process started from `{0}`:
each point of the previous set picks one neighbour and the picked points are added. -/
inductive Reach : ℕ → Finset (ℤ × ℤ) → Prop
  | zero : Reach 0 {(0, 0)}
  | step {i : ℕ} {S : Finset (ℤ × ℤ)} (f : ℤ × ℤ → ℤ × ℤ) :
      Reach i S → (∀ p ∈ S, Adj p (f p)) → Reach (i + 1) (S ∪ S.image f)

theorem main : ∀ i ∈ ({1, 2, 3, 4} : Finset ℕ),
    (∃ S, Reach i S ∧ S.card = 2 ^ i) ∧ (∀ S, Reach i S → S.card ≤ 2 ^ i) := by sorry

end OMA.S_mo_442690
