import Mathlib

/-!
# OEIS A238256: the distribution of A060308 applied to the noncomposites

Source: https://oeis.org/A238256
Credit: Sudharsan Rajendiran

A060308(n) is the largest prime <= 2n; it takes the values 2, 3, 5, 7, 11, ... with
multiplicities 1, 1, 1, 2, 1, 2, ... A238256 uses this distribution with the noncomposites
1, 2, 3, 5, 7, ... (A008578) instead of the primes: a(n) is the k-th noncomposite, where k is
the number of distinct values among A060308(1), ..., A060308(n).

The entry (Paul Curtz, 2014) conjectures: a(n) is the greatest noncomposite dividing A238691(n-1).
Here A238691(m) = A190339(m) / A224911(m), where A190339(m) is the denominator of the subdiagonal
entry T(m+1, m) of the difference table of the Bernoulli numbers (T(0, j) = B_j with B_1 = +1/2,
i.e. Mathlib bernoulli', and T(i+1, j) = T(i, j+1) - T(i, j)), and A224911(m) is the greatest
prime dividing A190339(m).

Conventions: offset 1 for a; the theorem is stated for all n >= 1. Noncomposite k (1-indexed) is
1 for k = 1 and the (k-1)-th prime otherwise. Denominators are those of the reduced rationals.
-/

namespace OMA.S_oeis_a238256

/-- A060308(n): the largest prime <= 2n. -/
noncomputable def A060308 (n : ℕ) : ℕ :=
  sSup {p : ℕ | p.Prime ∧ p ≤ 2 * n}

/-- The k-th noncomposite (1-indexed): 1, 2, 3, 5, 7, 11, ... -/
noncomputable def noncomposite (k : ℕ) : ℕ :=
  if k ≤ 1 then 1 else Nat.nth Nat.Prime (k - 2)

/-- A238256(n), offset 1. -/
noncomputable def a (n : ℕ) : ℕ :=
  noncomposite ((Finset.Icc 1 n).image A060308).card

/-- The difference table of the Bernoulli numbers B_j (B_1 = +1/2). -/
noncomputable def T : ℕ → ℕ → ℚ
  | 0, j => bernoulli' j
  | i + 1, j => T i (j + 1) - T i j

/-- A190339(m): the denominator of T(m+1, m). -/
noncomputable def A190339 (m : ℕ) : ℕ :=
  (T (m + 1) m).den

/-- A224911(m): the greatest prime dividing A190339(m). -/
noncomputable def A224911 (m : ℕ) : ℕ :=
  sSup {p : ℕ | p.Prime ∧ p ∣ A190339 m}

/-- A238691(m) = A190339(m) / A224911(m). -/
noncomputable def A238691 (m : ℕ) : ℕ :=
  A190339 m / A224911 m

theorem main : ∀ n : ℕ, 1 ≤ n →
    a n = sSup {d : ℕ | d ∣ A238691 (n - 1) ∧ (d = 1 ∨ d.Prime)} := by
  sorry

end OMA.S_oeis_a238256
