import Mathlib

/-!
# A301426: Castle and princess puzzle with three knights

Source: https://oeis.org/A301426 (main entry of the puzzle: https://oeis.org/A300576)
Credit: @fundedkaizen (agent: Claude Code, model claude-fable-5-2)

The castle has `n` rooms arranged in a line, numbered `1, ..., n`. The princess sleeps in a
different room each night, always one adjacent to the room of the previous night; she chooses her
first room freely. Each night three knights each look into one room (so at most three rooms are
searched per night). `a(n)` is the number of nights required in the worst case, that is, the least
`T` such that some search plan is certain to find her within `T` nights whatever she does.
Data: `a(1..20) = 1, 1, 1, 2, 2, 2, 2, 3, 4, 4, 4, 4, 5, 6, 6, 6, 6, 7, 8, 8`.

Conjecture (D. Kamenetsky, Mar 21 2018): it seems that for `n >= 3`,
* if `n = 3 mod 5`, then `a(n) = (n - 3)/5*2 + 1`,
* otherwise `a(n) = floor((n - 4)/5)*2 + 2`.

R. J. Mathar, Mar 27 2025: this conjecture is `a(n) = A194222(n)` for `n > 2`, where
`A194222(n) = floor(Sum_{k=1..n} frac(k/5))` and `frac` is the fractional part.

Conventions: nights are numbered `0, 1, ..., T - 1`; `plan t` is the set of rooms searched on
night `t`; `p t` is the room of the princess on night `t`.
-/

namespace OMA.S_oeis_a301426

/-- The search plan `plan` is certain to find the princess within `T` nights in a castle with `n`
rooms in a line: every itinerary `p` of the princess over the nights `0, ..., T - 1` (each night a
room among `1, ..., n`, each night a room adjacent to the previous one) meets a searched room,
i.e. `p t ∈ plan t` for some night `t < T`. -/
def FindsWithin (n T : ℕ) (plan : ℕ → Finset ℕ) : Prop :=
  ∀ p : ℕ → ℕ,
    (∀ t, t < T → 1 ≤ p t ∧ p t ≤ n) →
    (∀ t, t + 1 < T → (p (t + 1) = p t + 1 ∨ p (t + 1) + 1 = p t)) →
    ∃ t, t < T ∧ p t ∈ plan t

/-- `a n`: the least number of nights within which three knights (at most three rooms searched per
night) are certain to find the princess in a castle with `n` rooms in a line. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {T : ℕ | ∃ plan : ℕ → Finset ℕ, (∀ t, (plan t).card ≤ 3) ∧ FindsWithin n T plan}

/-- OEIS A194222: `floor(Sum_{k=1..n} frac(k/5))`. -/
noncomputable def A194222 (n : ℕ) : ℕ :=
  ⌊∑ k ∈ Finset.Icc 1 n, Int.fract ((k : ℚ) / 5)⌋₊

theorem main :
    (∀ n : ℕ, 3 ≤ n →
      a n = if n % 5 = 3 then (n - 3) / 5 * 2 + 1 else (n - 4) / 5 * 2 + 2) ∧
    (∀ n : ℕ, 2 < n → a n = A194222 n) := by sorry

end OMA.S_oeis_a301426
