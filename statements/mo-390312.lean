import Mathlib

/-!
# Integral domains whose comaximal pairs need division chains of length exactly n

Source: https://mathoverflow.net/questions/390312

Credit: Sudharsan Rajendiran

For an integral domain `R` and `a, b ∈ R`, a division chain for `(a, b)` is a sequence with
`r₋₁ = a`, `r₀ = b` and `rₙ = rₙ₋₁ sₙ + rₙ₋₂` (`n > 0`) for some `sₙ ∈ R`; it terminates at
length `n` if `rₙ = 0` and `rᵢ ≠ 0` for `i < n`. Cooke and Weinberger (1975, under GRH) showed
that for rings of `S`-integers with infinite unit group every comaximal pair has a terminating
chain of length `5`, which is best possible in some cases. The asker asks for a reference for
the following claim, which we state as posed: for each `n > 5` there is an integral domain `R`
in which every comaximal pair `(a, b)` (`aR + bR = R`) has a division chain terminating at
length (at most) `n`, while some comaximal pair has no terminating chain of smaller length.

Formalization conventions.
* `rem a b s k` is `r_(k-1)`: `rem a b s 0 = a`, `rem a b s 1 = b`, and
  `rem a b s (k+2) = rem a b s (k+1) * s (k+2) + rem a b s k`; the quotients are an arbitrary
  `s : ℕ → R`.
* `TermBy a b m` says some chain has `r_m = 0`. A chain reaching `0` within `n` steps
  terminates (at its first zero) at some length `≤ n`, so `∃ m ≤ n, TermBy a b m` says the
  pair has a chain terminating at length at most `n`, and `∀ m < n, ¬ TermBy a b m` says it has
  no chain terminating at a smaller length. We read the asker's length `n` for every pair as
  at most `n`, with `n` attained, matching the sense in which `5` is best possible above.
* Comaximality `aR + bR = R` is `IsCoprime a b`.
-/

namespace OMA.S_mo_390312

/-- The division-chain remainders: `rem a b s k = r_(k-1)` with quotients `s`. -/
def rem {R : Type} [CommRing R] (a b : R) (s : ℕ → R) : ℕ → R
  | 0 => a
  | 1 => b
  | (k + 2) => rem a b s (k + 1) * s (k + 2) + rem a b s k

/-- Some division chain for `(a, b)` has `r_m = 0`. -/
def TermBy {R : Type} [CommRing R] (a b : R) (m : ℕ) : Prop :=
  ∃ s : ℕ → R, rem a b s (m + 1) = 0

theorem main :
    ∀ n : ℕ, 5 < n →
      ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R),
        (∀ a b : R, IsCoprime a b → ∃ m ≤ n, TermBy a b m) ∧
        (∃ a b : R, IsCoprime a b ∧ ∀ m < n, ¬ TermBy a b m) := by
  sorry

end OMA.S_mo_390312
