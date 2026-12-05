import Mathlib

/-!
# A342309: first term of the longest prime arithmetic progression with common difference n

Claim: for n ≥ 1, let A123556(n) be the number of terms of the longest arithmetic progression
of primes with common difference n. Then A342309(n) is the least first term of such a
progression of that length. The first 21 terms coincide with A053669(n) (the least prime not
dividing n), and a(22) = 7 (the progression (7, 29)), while A053669(22) = 3.

Source: https://oeis.org/A342309
-/
-- Credit: @max-otc

namespace OMA.S_oeis_a342309

/-- A053669: the smallest prime not dividing `n`. -/
noncomputable def A053669 (n : ℕ) : ℕ :=
  sInf {p : ℕ | p.Prime ∧ ¬ p ∣ n}

/-- A123556: the number of primes in the longest arithmetic progression of primes with common
difference `n`. -/
noncomputable def A123556 (n : ℕ) : ℕ :=
  sSup {L : ℕ | ∃ q : ℕ, ∀ j < L, (q + j * n).Prime}

/-- A342309: the least first term of an arithmetic progression of `A123556 n` primes with
common difference `n`. -/
noncomputable def A342309 (n : ℕ) : ℕ :=
  sInf {q : ℕ | ∀ j < A123556 n, (q + j * n).Prime}

theorem main :
    (∀ n : ℕ, 1 ≤ n → n ≤ 21 → A342309 n = A053669 n) ∧
      A342309 22 = 7 ∧ A053669 22 = 3 := by
  sorry

end OMA.S_oeis_a342309
