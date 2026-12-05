import Mathlib

/-!
# A060649: Smallest squarefree number k == 3 (mod 4) such that Q(sqrt(-k)) has class number n, or 0 if no such k exists.

Source: https://oeis.org/A060649
Credit: @jsnider3

Formalizes the conjectures recorded in A060649:
* From Jianing Song, May 08 2021: Conjecture 1: a(n) > 0 for all n; Conjecture 2: a(n) = o(n^2).
* Conjecture: this is also the smallest absolute value of negative fundamental discriminant d for
  class number n. This is to say, for even n, if a(n) > 0 and A344072(n/2) > 0, then
  A344072(n/2) > a(n). - Jianing Song, Oct 03 2022
* Conjecture: except a(1)=3, a(n) is congruent 7 (mod 8). - Ralf Stephan, May 23 2026

Conventions:
* For k >= 1, Q(sqrt(-k)) is `AdjoinRoot (X^2 + k)` over Q, as in
  FormalConjectures/Wikipedia/ClassNumberProblem.lean (X^2 + k is irreducible over Q for k >= 1), and
  `h k` is its class number `NumberField.classNumber`.
* A060649 has offset 1: `a n` is the least squarefree k with k % 4 = 3 and h(k) = n, and 0 if there is
  none (`sInf` of the empty set is 0, and 0 is not such a k). Counting reduced binary quadratic forms
  of discriminant -k reproduces the 50 listed terms 3, 15, 23, 39, 47, 87, ...
* A344072(m) (offset 1) is the least even fundamental discriminant k (meaning -k is one) with
  h(-k) = 2m, and 0 if there is none. As in A344072, these k are the k = 4j with j squarefree and
  j % 4 = 1 or 2, and then the field is Q(sqrt(-j)) (`b m`). The name of A344072 says class number
  2m; its comment repeats the description with class number m, but its data (20, 56, 104, ...) are
  for class number 2m, which is used here.
* Conjecture 1 is stated for n >= 1 (the offset). Conjecture 2 is `Asymptotics.IsLittleO` at
  infinity in the reals. Conjecture 3 is stated in the form given after This is to say (for odd n
  the first sentence holds automatically, since the only negative fundamental discriminants with odd
  class number are -3, -4, -8 and -p with p prime, p == 3 (mod 4)). Conjecture 4 is stated for
  n >= 2.
-/

namespace OMA.S_oeis_a060649

open Polynomial

open Classical in
/-- The class number of Q(sqrt(-k)) (and 0 if X^2 + k were reducible, which does not happen for
k >= 1). -/
noncomputable def h (k : ℕ) : ℕ :=
  if hk : Irreducible (X ^ 2 + C (k : ℚ)) then
    have := Fact.mk hk
    NumberField.classNumber (AdjoinRoot (X ^ 2 + C (k : ℚ)))
  else 0

/-- A060649 (offset 1). -/
noncomputable def a (n : ℕ) : ℕ := sInf {k : ℕ | Squarefree k ∧ k % 4 = 3 ∧ h k = n}

/-- A344072 (offset 1): the least even fundamental discriminant k with h(-k) = 2m, or 0. -/
noncomputable def b (m : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ j : ℕ, k = 4 * j ∧ Squarefree j ∧ (j % 4 = 1 ∨ j % 4 = 2) ∧ h j = 2 * m}

/-- The conjectures recorded in A060649. -/
theorem main :
    (∀ n : ℕ, 1 ≤ n → 0 < a n) ∧
    Asymptotics.IsLittleO Filter.atTop (fun n : ℕ => (a n : ℝ)) (fun n : ℕ => (n : ℝ) ^ 2) ∧
    (∀ n : ℕ, 1 ≤ n → Even n → 0 < a n → 0 < b (n / 2) → a n < b (n / 2)) ∧
    (∀ n : ℕ, 2 ≤ n → a n % 8 = 7) := by
  sorry

end OMA.S_oeis_a060649
