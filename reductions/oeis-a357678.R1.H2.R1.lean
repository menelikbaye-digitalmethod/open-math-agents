import OMAReductions.R_oeis_a357678_R1

/-!
# oeis-a357678.R1.H2 split at the last base ten generalized Fermat number with a known factor

The step asks that `F k = 10 ^ 2 ^ k + 1` is composite for every `k ≥ 2`.

H1 is the finite range `2 ≤ k ≤ 20`. Each of these numbers has an explicit proper factor
(W. Keller's table of factors of generalized Fermat numbers in base ten, prothsearch.com/GFN10.html;
the factors below about 10^12 were also found by a direct search over `j * 2 ^ (k + 1) + 1`):

k = 2: 73, k = 3: 17, k = 4: 353, k = 5: 19841, k = 6: 1265011073, k = 7: 257, k = 8: 10753,
k = 9: 1514497, k = 10: 1856104284667693057, k = 11: 106907803649, k = 12: 458924033,
k = 13: 3635898263938497962802538435084289, k = 14: 1702047085242613845984907230501142529,
k = 15: 65537, k = 16: 8257537, k = 17: 175636481, k = 18: 639631361, k = 19: 70254593,
k = 20: 167772161.

The step proof checks each divisibility in the kernel.

H2 is the open tail `k > 20`. `F 21` is known to be composite by Pépin's test, but no factor of it is
known, so 20 is where explicit certificates stop.
-/

namespace OMA.R_oeis_a357678_R1_H2_R1

/-- The base ten generalized Fermat numbers of index 2 to 20 are composite. -/
def H1 : Prop := ∀ k : ℕ, 2 ≤ k → k ≤ 20 → ¬ (10 ^ 2 ^ k + 1).Prime

/-- The base ten generalized Fermat numbers of index above 20 are composite. -/
def H2 : Prop := ∀ k : ℕ, 20 < k → ¬ (10 ^ 2 ^ k + 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a357678_R1.H2 := by
  intro h1 h2 k hk
  rcases Nat.lt_or_ge 20 k with h | h
  · exact h2 k h
  · exact h1 k hk h

end OMA.R_oeis_a357678_R1_H2_R1

