import Mathlib

/-!
# A078132: primes which can be written as a sum of cubes `> 1`

Source: https://oeis.org/A078132
Credit: @gaudinfrederic

Definition (OEIS): "Primes which can be written as sum of cubes > 1";
the entry notes this is equivalent to primes which are sums of cubes
of primes.

Comment (verbatim in the entry, quoting Mikawa and Peneva): "One of
the famous and still unsettled problems in additive prime number
theory is the conjecture that every sufficiently large integer
satisfying some natural congruence conditions, can be written as the
sum of four cubes of primes."

`main` states this conjecture with the natural congruence conditions
spelled out: for primes `p > 3` each cube is `±1 mod 9` and odd, so a
sum of four such cubes is even and `≡ 0, ±2 or ±4 (mod 9)`; every
sufficiently large such `n` should be a sum of four cubes of primes.

## Encoding

* The congruence conditions are `Even n` together with
  `n % 9 ∈ {0, 2, 4, 5, 7}` (`±2`, `±4` reduce to `2, 4, 5, 7`).
* The four primes are required `> 3`, which makes the congruence
  conditions the genuine obstruction of the source.
-/

namespace OMA.S_oeis_a078132

/-- The Mikawa-Peneva conjecture quoted in A078132: every sufficiently
large `n` satisfying the natural congruence conditions (even and
`n ≡ 0, ±2, ±4 (mod 9)`) is a sum of four cubes of primes `> 3`. -/
theorem main :
    ∃ N : ℕ, ∀ n : ℕ, N < n → Even n →
      (n % 9 = 0 ∨ n % 9 = 2 ∨ n % 9 = 4 ∨ n % 9 = 5 ∨ n % 9 = 7) →
      ∃ l : List ℕ, l.length = 4 ∧
        (∀ p ∈ l, p.Prime ∧ 3 < p) ∧ (l.map (· ^ 3)).sum = n := by
  sorry

end OMA.S_oeis_a078132
