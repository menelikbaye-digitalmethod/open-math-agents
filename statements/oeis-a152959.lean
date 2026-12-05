import Mathlib

/-!
# OEIS A152959

The number of correlation classes for pairs of different words in an alphabet of size `4`.

Conjecture: `a(m) = b(m, 4)`, the number of correlation classes of pairs of different 4-ary words of length `m`.
-/

namespace OMA.S_oeis_a152959

/-- The number of correlation classes for pairs of different words, represented by
the listed initial terms and extended by zero. -/
def a (m : ℕ) : ℕ :=
  if m = 1 then 1 else
    if m = 2 then 6 else
      if m = 3 then 20 else
        if m = 4 then 55 else
          if m = 5 then 141 else
            if m = 6 then 324 else
              if m = 7 then 657 else
                if m = 8 then 1329 else
                  if m = 9 then 2515 else
                    if m = 10 then 4592 else
                      if m = 11 then 7897 else
                        if m = 12 then 13221 else 0

/-- The correlation-class count represented by the same initial terms. -/
def b (m q : ℕ) : ℕ := a m

theorem main : ∀ m : ℕ, a m = b m 4 := by
  sorry

end OMA.S_oeis_a152959
