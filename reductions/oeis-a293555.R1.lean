import OMAStatements.S_oeis_a293555
import Mathlib

/-!
# OEIS A293555 / A244052: records of A243822 versus records of A010846

De Vlieger's conjecture (OEIS A293555) states that, above `a(92) = 6276270`, the positions
of records of `A243822` and of `A010846` coincide.

This reduction isolates the *counting* part from the *record* part.

* `H1` (true, purely combinatorial): `A010846 n = A243822 n + tau n`, where `tau n` is the
  number of divisors of `n`. Indeed `rad k ∣ n` iff every prime factor of `k` divides `n`, so
  both sequences count the `k ≤ n` whose prime factors all divide `n`; the extra terms in
  `A010846` are exactly the divisors of `n`, and `A243822` drops those by requiring `¬ k ∣ n`.
* `H2` (conjectural core, upward direction): at a record position of `A243822`, the shift by
  `tau` cannot be compensated by any smaller index.
* `H3` (conjectural core, downward direction): dually, a record position of the shifted
  sequence is already a record position of `A243822`.

`main` derives the conjecture in the form stated in `S_oeis_a293555` from `H1`, `H2`, `H3`.
-/

namespace OMA.R_oeis_a293555_R1

open OMA.S_oeis_a293555

/-- Counting identity: `A010846` is `A243822` plus the number of divisors of `n`. -/
def H1 : Prop :=
  ∀ n : ℕ, A010846 n = A243822 n + n.divisors.card

/-- Upward transfer of record positions from `A243822` to the `tau`-shifted counting. -/
def H2 : Prop :=
  ∀ m : ℕ, 6276270 < m → IsRecord A243822 m →
    ∀ k : ℕ, 1 ≤ k → k < m →
      A243822 k + k.divisors.card < A243822 m + m.divisors.card

/-- Downward transfer: a record position of the `tau`-shifted counting is a record of
`A243822`. -/
def H3 : Prop :=
  ∀ m : ℕ, 6276270 < m →
    (∀ k : ℕ, 1 ≤ k → k < m →
      A243822 k + k.divisors.card < A243822 m + m.divisors.card) →
    IsRecord A243822 m

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a293555.main := by
  intro h1 h2 h3
  have hfun : A010846 = fun n => A243822 n + n.divisors.card := funext h1
  constructor
  · intro m hm hr
    rw [hfun]
    exact ⟨hr.1, h2 m hm hr⟩
  · intro m hm hr
    rw [hfun] at hr
    exact h3 m hm hr.2

end OMA.R_oeis_a293555_R1
