import OMAStatements.S_oeis_a093504

-- Reduction oeis-a093504.R1 of A093504: A093503(k) is a term if A093503(k) and A093503(k+1) are successive primes.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# A093504: finite part and open tail

`b k` and `b (k + 1)` are successive primes exactly when no prime lies in `(b k, b k + k]`.

* `H1` (finite, provable by computation): among `k ≤ 500`, the values `b k` with this property are
  exactly `2, 3, 23, 113` (`k = 0, 1, 5, 13`). Computing `b` up to `k = 501` needs primality only
  below `129553`, i.e. trial division up to `360`.
* `H2` (open core): for every `k > 500` there is a prime in `(b k, b k + k]`. As `b k` is about
  `k^2 / 2`, this is a prime gap of at most `sqrt (2 x)` near `x = b k`. That is stronger than
  Legendre's conjecture and beyond the Baker-Harman-Pintz exponent `0.525` (it follows from
  Cramér's conjecture, see note #117480).

A check up to `k = 1200` finds only `k = 0, 1, 5, 13`. `main` is set extensionality with a split
of `k` at `500`.
-/

namespace OMA.R_oeis_a093504_R1

open OMA.S_oeis_a093504

/-- Finite part: the terms coming from `k ≤ 500` are exactly `2, 3, 23, 113`. -/
def H1 : Prop := ∀ x : ℕ,
    (∃ k : ℕ, k ≤ 500 ∧ b k = x ∧ Successive (b k) (b (k + 1))) ↔ x ∈ ({2, 3, 23, 113} : Set ℕ)

/-- Open tail: no `k > 500` gives successive primes. -/
def H2 : Prop := ∀ k : ℕ, 500 < k → ¬ Successive (b k) (b (k + 1))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a093504.main := by
  intro h1 h2
  ext x
  constructor
  · rintro ⟨k, hbk, hs⟩
    rcases le_or_gt k 500 with hk | hk
    · exact (h1 x).mp ⟨k, hk, hbk, hs⟩
    · exact absurd hs (h2 k hk)
  · intro hx
    obtain ⟨k, _, hbk, hs⟩ := (h1 x).mpr hx
    exact ⟨k, hbk, hs⟩

end OMA.R_oeis_a093504_R1
