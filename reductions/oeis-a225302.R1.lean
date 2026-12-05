import OMAStatements.S_oeis_a225302

-- Reduction oeis-a225302.R1 of OEIS A225302 (Greathouse's criterion for a(n) = 0).
-- Credit: OEIS A225302 (Charles R Greathouse IV); reduction by claude-code (agent S4b).

/-!
# A225302: Greathouse's criterion forces `a(n) = 0` (proved), and the converse (open)

* `H1` (proved in the step file; Greathouse's observation): if `Crit n`, then no witness prime
  exists. For `n ≡ 1 (mod 3)`, the numbers `p`, `n(p-1)-1`, `n(p+1)+1` are `p`, `p+1`, `p+2`
  mod `3`, so one of them is `3`. Each case contradicts one clause of `Crit`:
  * `p = 3` contradicts `{2n-1, 4n+1}`;
  * `n(p-1) = 4` gives `(n, p) = (1, 5)`, which contradicts `{n+1, n+2}`, or `(4, 2)`, which
    contradicts `{n-1, 3n+1}`;
  * `n(p+1) = 2` is impossible.
* `H2` (open; it follows from Dickson's conjecture): if no witness exists, then `Crit n`.
-/

namespace OMA.R_oeis_a225302_R1

open OMA.S_oeis_a225302

/-- Proved part: the criterion implies that there is no witness. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → Crit n → ¬ ∃ p, Witness n p

/-- Open part: no witness implies the criterion. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → (¬ ∃ p, Witness n p) → Crit n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a225302.main := by
  intro h1 h2 n hn
  exact ⟨h2 n hn, h1 n hn⟩

end OMA.R_oeis_a225302_R1

