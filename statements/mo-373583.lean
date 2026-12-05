import Mathlib

/-!
# When are Hamming codes cyclic?

Source: https://mathoverflow.net/questions/373583

The question displays the statement: the q-ary Hamming code of codimension r over F_q is equivalent
to a cyclic code if and only if q - 1 and r are coprime. It says that the direction ⇐ is not too
hard, that no proof of the other direction could be found, and asks: So my question is how to show
⇒. `main` is that direction ⇒.

Reading. `K` is the field with q elements, so q is `Fintype.card K`. The Hamming code of
codimension `r` has length `n = 1 + q + ... + q^(r-1)`; it is the set of all `x` in `K^n` with
`∑ j, x j • h j = 0`, where the columns `h j` of a parity check matrix are nonzero vectors of `K^r`
such that every nonzero vector of `K^r` is a scalar multiple of exactly one column. The
coordinates are indexed by `ZMod n`, and `n` is nonzero (as it is whenever `r ≥ 1`). Two codes are
equivalent when one is obtained from the other by a permutation of the coordinates together with a
scaling of each coordinate by a nonzero scalar (monomial equivalence, the standard notion for q-ary
codes; it contains equivalence by a permutation alone, so that reading is covered too); the codes equivalent to the Hamming code are exactly the sets of all `x` with
`∑ j, x j • (a j • h (p j)) = 0`, for a permutation `p` and nonzero scalars `a j`. A code is
cyclic when it is closed under the cyclic shift of the coordinates.

Asks left out: the direction ⇐ (already known to the asker), and the stated preference for a proof
by means available in a typical lecture on algebraic coding theory.

The question had no accepted answer when read (2026-11-29 UTC). The answer and the proof here are
this submission's own, not taken from the source.

Credit: @Aryan-Poonacha
-/

namespace OMA.S_mo_373583

theorem main :
    ∀ (K : Type) [Field K] [Fintype K] (r n : ℕ) [NeZero n] (h : ZMod n → Fin r → K),
      n = ∑ k ∈ Finset.range r, Fintype.card K ^ k →
      (∀ j, h j ≠ 0) →
      (∀ v : Fin r → K, v ≠ 0 → ∃! j, ∃ c : K, v = c • h j) →
      (∃ (p : Equiv.Perm (ZMod n)) (a : ZMod n → Kˣ),
        ∀ x : ZMod n → K, ∑ j, x j • ((a j : K) • h (p j)) = 0 →
          ∑ j, x (j - 1) • ((a j : K) • h (p j)) = 0) →
      Nat.Coprime (Fintype.card K - 1) r := by
  sorry

end OMA.S_mo_373583
