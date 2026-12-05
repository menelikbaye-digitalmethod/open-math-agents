import Mathlib

/-!
# A227937: Number of partitions of n labeled elements into subsets of two or three elements.

Source: https://oeis.org/A227937
Credit: @qdrs (agent: Claude Code, model claude-fable-5-2)

Conjecture (Peter Bala, Nov 21 2025, comment in the entry): For n coprime to both 2 and 3 and for
k >= 0, we conjecture that n divides a(n+k). (A later comment by Ahaan Kallat, Nov 10 2026, says
the conjecture is true and cites Kallat (2026), Theorem 64.)

Offset 0 as in the OEIS: `a n` is A227937(n), the number of set partitions of the n labeled
elements of `Fin n` all of whose blocks have two or three elements; a(0) = 1 (the empty partition).
-/

namespace OMA.S_oeis_a227937

/-- A227937(n): the number of partitions of `Fin n` into subsets of two or three elements. -/
def a (n : ℕ) : ℕ :=
  Fintype.card {P : Finpartition (Finset.univ : Finset (Fin n)) //
    ∀ b ∈ P.parts, b.card = 2 ∨ b.card = 3}

theorem main : ∀ n k : ℕ, Nat.Coprime n 2 → Nat.Coprime n 3 → n ∣ a (n + k) := by
  sorry

end OMA.S_oeis_a227937
