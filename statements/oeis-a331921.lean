import Mathlib

/-!
# OEIS A331921: iterated automorphism groups of cyclic groups stabilize

Source: https://oeis.org/A331921
Credit: Sudharsan Rajendiran

A331921(n) is the number of iterations of the map `G ↦ Aut(G)`, starting from the cyclic group
`C_n`, needed to reach stability: the smallest `m ≥ 0` such that `Aut^{m+r}(C_n)` is isomorphic to
`Aut^m(C_n)` for some `r > 0`, or `-1` if the iteration never stabilizes. Sébastien Palcoux
conjectured (Feb 2020) that `a(n) ≠ -1` for all `n`, i.e. for every `n ≥ 1` the sequence of iterated
automorphism groups of `C_n` is eventually periodic up to group isomorphism. That is what we state.

Conventions: offset 1; `C_n` is `Multiplicative (ZMod n)` for `n ≥ 1`; `Aut(G)` is Mathlib's
`MulAut G`. The tower is a sequence of groups packaged as `Σ G : Type, Group G`.
-/

namespace OMA.S_oeis_a331921

/-- The iterated automorphism groups `Aut^k(C_n)`, `k = 0, 1, 2, ...`. -/
def tower (n : ℕ) : ℕ → Σ G : Type, Group G
  | 0 => ⟨Multiplicative (ZMod n), inferInstance⟩
  | k + 1 =>
    letI := (tower n k).2
    ⟨MulAut (tower n k).1, inferInstance⟩

/-- Two packaged groups are isomorphic. -/
def Iso (X Y : Σ G : Type, Group G) : Prop :=
  letI := X.2
  letI := Y.2
  Nonempty (X.1 ≃* Y.1)

theorem main : ∀ n : ℕ, 1 ≤ n → ∃ m r : ℕ, 0 < r ∧ Iso (tower n (m + r)) (tower n m) := by
  sorry

end OMA.S_oeis_a331921
