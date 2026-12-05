import Mathlib

/-!
# OEIS A358312. Finite components of the prime symmetry graph

Source: https://oeis.org/A358312
Credit: @retiredrats

Kalmynin proves a stronger statement assuming an asymptotic form of
Dickson's conjecture (https://math.colgate.edu/~integers/v2/v2.pdf).
Each row of the OEIS table gives one representative per isomorphism class
of finite connected components of that order. The asserted row lengths are
the numbers of all connected graphs up to isomorphism. The table starts at
order two, so asymmetric odd primes do not contribute.
-/

namespace OMA.S_oeis_a358312

abbrev OddPrime := {p : ℕ // p.Prime ∧ Odd p}

/-- Adjacency in the prime symmetry graph is equality of the distance and shifted gcd. -/
def symmetryGraph : SimpleGraph OddPrime where
  Adj p q := p ≠ q ∧ Nat.dist p.val q.val = Nat.gcd (p.val - 1) (q.val - 1)
  symm := by
    constructor
    rintro p q ⟨hne, h⟩
    refine ⟨hne.symm, ?_⟩
    calc
      Nat.dist q.val p.val = Nat.dist p.val q.val := Nat.dist_comm _ _
      _ = Nat.gcd (p.val - 1) (q.val - 1) := h
      _ = _ := Nat.gcd_comm _ _
  loopless := by
    constructor
    rintro p ⟨hne, _⟩
    exact hne rfl

/-- Every finite connected graph of order at least two occurs as an entire component. -/
theorem main : ∀ n : ℕ, 2 ≤ n → ∀ H : SimpleGraph (Fin n), H.Connected →
    ∃ p : OddPrime, Nonempty (H ≃g (symmetryGraph.connectedComponentMk p).toSimpleGraph) := by
  sorry

end OMA.S_oeis_a358312
