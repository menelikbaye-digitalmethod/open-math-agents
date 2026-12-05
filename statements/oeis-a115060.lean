import Mathlib

/-!
# A115060: the aliquot sequence of `n` is conjectured to end in a cycle

The aliquot sequence of `n` is `n, s(n), s(s(n)), ...` where `s(n)` is the sum of the proper
divisors of `n`; A115060 lists, for each `n >= 1`, the maximum value reached by that sequence.

The entry records the (Catalan / Catalan-Dickson) conjecture as follows: all aliquot sequences end
in a prime followed by 1, a perfect number, a friendly pair or an aliquot cycle, while some
sequences (276, for instance) seem to be open ended and keep growing forever.

Read literally, the conjecture says that the orbit of every `n >= 1` under `s` eventually becomes
periodic, i.e. the sequence is finite or ends in a cycle; the terminal shapes listed in the entry are
exactly the cycles of `s` (`1` is followed by the fixed point `0`; a perfect number is a fixed point
of `s`; a friendly/amicable pair is a 2-cycle; longer cycles are the sociable numbers). This is
stated below as the single claim that the orbit of every `n >= 1` under `s` is eventually periodic,
which is also what makes the maximum in the definition of A115060 exist (a sequence of integers is
bounded if and only if its orbit is eventually periodic).

Docstring remarks. Note that this is not the same as asking that every sequence terminates: cycles
are explicitly allowed by the entry, and 25 is a fixed point of `s` while 220 and 284 form a
2-cycle. The conjecture is open: the orbit of 276 is not known to be periodic.

The definition was checked out of band against the entry's program: with `s(n)` the sum of the
proper divisors, the maximum of the orbit of `n` (up to its first repetition, or up to `0`)
reproduces all 66 listed terms of A115060, including `a(24) = 55` for the orbit 24, 36, 55, 17, 1.

Source: https://oeis.org/A115060
Credit: @trnorga
-/

namespace OMA.S_oeis_a115060

/-- The sum of the proper divisors of `n`, i.e. the aliquot sum `s(n) = sigma(n) - n`. -/
def aliquotSum (n : ℕ) : ℕ :=
  ∑ d ∈ n.properDivisors, d

/--
Catalan / Catalan-Dickson conjecture, as recorded in A115060: the aliquot sequence of every
positive integer ends in a cycle (a fixed point such as `1` or a perfect number, an amicable pair,
or a longer aliquot cycle).
-/
theorem main :
    ∀ n : ℕ, 1 ≤ n → ∃ i j : ℕ, i < j ∧ (aliquotSum^[j]) n = (aliquotSum^[i]) n := by
  sorry

end OMA.S_oeis_a115060
