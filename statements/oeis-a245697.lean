import Mathlib

/-!
# OEIS A245697: least k with (n! + k)/n and (n! - k)/n both prime

Source: https://oeis.org/A245697

A245697: "Least number k such that (n!+k)/n and (n!-k)/n are both prime."

Comment (Jens Kruse Andersen, Jul 30 2014, with a bracketed addition): "a(n) = n times (least m
such that (n-1)!+m and (n-1)!-m are both prime) = n*A075409(n-1). [Goldbach's conjecture would
then imply that a(n) always exists.]"

Conventions.
* `A n k` says that `(n! + k)/n` and `(n! - k)/n` are prime integers: both divisions are required
  to be exact, and `k ≤ n!` so that the natural-number subtraction is exact. `a(n)` is the least
  `k` with `A n k`, expressed with `IsLeast`.
* `B N m` says that `N + m` and `N - m` are both prime (`m ≤ N`, exact subtraction). The "least m
  such that (n-1)!+m and (n-1)!-m are both prime" of the comment, i.e. A075409(n-1), is the least
  `m` with `B ((n-1)!) m`.
* Offset 3; all quantifiers are over `n ≥ 3`. The first part states the formula in the form
  "`k` is `a(n)` if and only if `k = n * m` with `m` the least number such that `(n-1)! + m` and
  `(n-1)! - m` are both prime", which also covers existence on either side. The second part is
  the bracketed remark: Goldbach's conjecture (every even number `≥ 4` is a sum of two primes;
  a hypothesis only, not asserted) implies that `a(n)` exists for every `n ≥ 3`.
* Data check: the 17 DATA terms 0, 4, 25, 42, 133, 152, 279, 170, 121, 204, 1079, 938, 5295, 3632,
  2771, 1062, 1159 (n = 3..19) were reproduced in Python from the definition `A` (least `k` with
  both quotients exact and prime, deterministic Miller-Rabin).

Credit: @kristianstoyl
-/

namespace OMA.S_oeis_a245697

/-- `(n! + k)/n` and `(n! - k)/n` are both (integers and) prime. -/
def A (n k : ℕ) : Prop :=
  n ∣ n.factorial + k ∧ ((n.factorial + k) / n).Prime ∧
    k ≤ n.factorial ∧ n ∣ n.factorial - k ∧ ((n.factorial - k) / n).Prime

/-- `N + m` and `N - m` are both prime. -/
def B (N m : ℕ) : Prop := (N + m).Prime ∧ m ≤ N ∧ (N - m).Prime

/-- Goldbach's conjecture: every even number `≥ 4` is a sum of two primes. -/
def Goldbach : Prop := ∀ m : ℕ, 4 ≤ m → Even m → ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ m = x + y

/-- `a(n) = n * (least m with (n-1)! + m and (n-1)! - m both prime)`, and Goldbach's conjecture
implies that `a(n)` exists. -/
theorem main :
    (∀ n : ℕ, 3 ≤ n → ∀ k : ℕ,
      IsLeast {k | A n k} k ↔ ∃ m, k = n * m ∧ IsLeast {m | B ((n - 1).factorial) m} m) ∧
    (Goldbach → ∀ n : ℕ, 3 ≤ n → ∃ k : ℕ, IsLeast {k | A n k} k) := by sorry

end OMA.S_oeis_a245697
