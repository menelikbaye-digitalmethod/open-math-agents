import Mathlib

/-!
# A393030: Numbers that can be written in exactly three ways as s_1^x_1 + ... + s_t^x_t, with 0 < s_1 < ... < s_t and x_1 > ... > x_t > 1 for some t > 0, with the restriction that if s_1 = 1 then x_1 is the least possible.

Source: https://oeis.org/A393030
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A393030 (Alberto Zanoni, Jan 31 2026): Conjecture: The
sequence is finite and its last number is 1799.

Conventions:
* The sequence has offset 1 (data 17, 25, 33, 44, 82, 89, 90, 92, 96, 100, 101, 107, ...).
* A way of writing n is a nonempty list of pairs (s_i, x_i) of natural numbers with 0 < s_1 < ...
  < s_t, x_1 > ... > x_t > 1 and sum of the s_i^x_i equal to n; `List.Pairwise` expresses both
  chains of inequalities.
* The restriction `if s_1 = 1 then x_1 is the least possible` says that when the list starts with
  (1, x_1), then x_1 = x_2 + 1 if t > 1 and x_1 = 2 if t = 1 (the least exponent allowed by x_1 >
  x_2 > 1); it is the last clause of `Rep`. `ways n` is the number of such lists (`Set.ncard`; the
  set is finite).
* `The sequence is finite and its last number is 1799` says that 1799 is a term and every term is
  at most 1799.
-/

namespace OMA.S_oeis_a393030

/-- L is an admissible way of writing n. -/
def Rep (n : ℕ) (L : List (ℕ × ℕ)) : Prop :=
  L ≠ [] ∧ L.Pairwise (fun a b => a.1 < b.1 ∧ b.2 < a.2) ∧ (∀ a ∈ L, 0 < a.1 ∧ 1 < a.2) ∧
    (L.map (fun a => a.1 ^ a.2)).sum = n ∧
    (∀ x : ℕ, L = [(1, x)] → x = 2) ∧
    ∀ (x : ℕ) (b : ℕ × ℕ) (M : List (ℕ × ℕ)), L = (1, x) :: b :: M → x = b.2 + 1

/-- The number of admissible ways of writing n. -/
noncomputable def ways (n : ℕ) : ℕ := Set.ncard {L : List (ℕ × ℕ) | Rep n L}

/-- The conjecture recorded in A393030. -/
theorem main : ways 1799 = 3 ∧ ∀ n : ℕ, ways n = 3 → n ≤ 1799 := by
  sorry

end OMA.S_oeis_a393030
