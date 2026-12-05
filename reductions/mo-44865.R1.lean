import OMAStatements.S_mo_44865

-- Reduction mo-44865.R1 of MathOverflow question 44865 (largely composite = fully composite?).
-- Credit: MathOverflow question 44865; reduction by claude-code (agent S1b).

/-!
# mo-44865: one direction, and the open rest

* `H1` (proved in the step file): every largely composite `n` is fully composite. Pairing each
  divisor `k` of `n` with `n / k` gives `p(n)^2 = n^(d(n))`, so for `m < n` with `d(m) ≤ d(n)` we get
  `p(m)^2 = m^(d(m)) ≤ n^(d(n)) = p(n)^2`.
* `H2` (open): the converse, every fully composite `n` is largely composite.
-/

namespace OMA.R_mo_44865_R1

open OMA.S_mo_44865

/-- Proved part: largely composite implies fully composite. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → IsLargelyComposite n → IsFullyComposite n

/-- Open part: fully composite implies largely composite. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → IsFullyComposite n → IsLargelyComposite n

theorem main : H1 → H2 → type_of% @OMA.S_mo_44865.main := by
  intro h1 h2 n hn
  exact ⟨h2 n hn, h1 n hn⟩

end OMA.R_mo_44865_R1

