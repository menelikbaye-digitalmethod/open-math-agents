import Mathlib

/-!
# OEIS A047947: multiplicities of the admissible-tuple maximum

Sources: https://oeis.org/A047947 and https://oeis.org/A023193
Credit: @JensFred

For a positive width k, A023193(k) is the largest size of an admissible
subset of {0, ..., k-1} containing zero. Admissibility means that for
each prime at least one residue class is omitted. At positive index n,
A047947(n) counts the positive widths whose maximum is exactly n.
This uses A023193's finite definition and makes no prime-tuple assumption.
-/

namespace OMA.S_oeis_a047947

def IsAdmissible (offsets : Finset ℕ) : Prop :=
  ∀ p : ℕ, Nat.Prime p →
    ∃ r : ℕ, r < p ∧ ∀ a ∈ offsets, a % p ≠ r

open scoped Classical in
noncomputable def widthMaximum (k : ℕ) : ℕ :=
  ((Finset.range k).powerset.filter
    (fun offsets => 0 ∈ offsets ∧ IsAdmissible offsets)).sup Finset.card

def widthsWithMaximum (n : ℕ) : Set ℕ :=
  {k | 0 < k ∧ widthMaximum k = n}

theorem main : ∃! a : {n : ℕ // 0 < n} → ℕ,
    ∀ n, ∃ h : (widthsWithMaximum n.1).Finite, a n = h.toFinset.card := by
  sorry

end OMA.S_oeis_a047947
