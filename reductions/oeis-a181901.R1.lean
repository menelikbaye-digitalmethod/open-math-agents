import OMAStatements.S_oeis_a181901

-- Reduction oeis-a181901.R1 of OEIS A181901 (Sun: least modulus separating 2 s_k^2).
-- Credit: OEIS A181901 (Zhi-Wei Sun); reduction by claude-code (agent S4b).

/-!
# A181901: Sun's upper bound a(n) <= p(n+1) (proved), and the lower bound (open)

* `H1` (proved in the step file; Sun's observation recorded in the entry): for every `n ≥ 1`,
  the prime `q = p (n + 1)` separates `2 s_1^2, ..., 2 s_n^2`, so `a n ≤ p (n + 1)`. The values
  `s_k` are positive, `s_k + s_(k-1) = p_k`, and the `s_k` with `k` of one parity strictly
  increase with gaps `p_k - p_(k-1)` (even for `k ≥ 3`). So `s_k ≢ ± s_i (mod q)` for
  `1 ≤ i < k ≤ n`.
* `H2` (open): the matching lower bound `p (n + 1) ≤ a n` away from the four listed exceptions,
  together with the four exceptional values.
-/

namespace OMA.R_oeis_a181901_R1

open OMA.S_oeis_a181901

/-- Proved part (Sun): `a n ≤ p (n + 1)`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → a n ≤ p (n + 1)

/-- Open part: the lower bound off the exceptions, and the exceptional values. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    ((n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 9) →
      a n = if n = 1 then 1 else if n = 2 then 4 else if n = 4 then 9 else 25) ∧
    (¬ (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 9) → p (n + 1) ≤ a n)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a181901.main := by
  intro h1 h2 n hn
  by_cases hex : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 9
  · rw [(h2 n hn).1 hex]
    rcases hex with rfl | rfl | rfl | rfl <;> rfl
  · have h1' : n ≠ 1 := fun h => hex (Or.inl h)
    have h2' : n ≠ 2 := fun h => hex (Or.inr (Or.inl h))
    have h4' : n ≠ 4 := fun h => hex (Or.inr (Or.inr (Or.inl h)))
    have h9' : n ≠ 9 := fun h => hex (Or.inr (Or.inr (Or.inr h)))
    rw [if_neg h1', if_neg h2', if_neg h4', if_neg h9']
    exact le_antisymm (h1 n hn) ((h2 n hn).2 hex)

end OMA.R_oeis_a181901_R1

