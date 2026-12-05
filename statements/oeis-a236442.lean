import Mathlib

/-!
# OEIS A236442: n = k + m with A000009(k) + A047967(m) prime

Source: https://oeis.org/A236442 (OEIS Foundation, CC BY-SA 4.0).

Entry: Number of ordered ways to write n = k + m with k > 0 and m > 0 such that
A000009(k) + A047967(m) is prime.

Conjecture (Zhi-Wei Sun, Jan 26 2014), part (i): a(n) > 0 for all n > 2.

Formalization notes:
* A000009(k) is the number of partitions of k into distinct parts and A047967(m)
  the number of partitions of m with at least one part repeated; both are
  counted among the partitions `Nat.Partition`, by whether the multiset of parts
  has no duplicates (`Multiset.Nodup`).
* Only part (i) is stated; parts (ii) and (iii) are separate conjectures.
-/

namespace OMA.S_oeis_a236442

/-- A000009(n): partitions of n into distinct parts. -/
def q (n : ℕ) : ℕ := (Finset.univ.filter fun π : Nat.Partition n => π.parts.Nodup).card

/-- A047967(n): partitions of n with at least one repeated part. -/
def r (n : ℕ) : ℕ := (Finset.univ.filter fun π : Nat.Partition n => ¬ π.parts.Nodup).card

/-- Every n > 2 is k + m with k, m > 0 and A000009(k) + A047967(m) prime. -/
theorem main :
    ∀ n : ℕ, 2 < n → ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = n ∧ (q k + r m).Prime := by
  sorry

end OMA.S_oeis_a236442
