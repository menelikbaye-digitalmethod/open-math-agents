import OMAStatements.S_oeis_a275412

-- Reduction oeis-a275412.R1 of OEIS A275412 (least k with phi(k n) = phi(k n + 1)). Credit: OEIS A275412 and its
-- authors; reduction by claude-code (agent S3b).

/-!
# A275412: the multiplicative properties of the least k, and the sigma/phi comparison

The statement is a conjunction of three claims.
* `H1` (proved in the step file): claims (1) and (2). If no `k` works for `n`, none works for `m n` (a witness
  `k` for `m n` gives the witness `k m` for `n`); and if `c ∣ a(n) = c j`, then `j` works for `c n`, while a
  smaller witness `j'` for `c n` would give the witness `c j' < a(n)` for `n`.
* `H2` (open core): claim (3), the conjecture of the entry that `A275337(n) = 0` forces `a(n) = 0`.
-/

namespace OMA.R_oeis_a275412_R1

open OMA.S_oeis_a275412

/-- Proved part: claims (1) and (2) of the entry. -/
def H1 : Prop :=
  (∀ n : ℕ, 0 < n → a n = 0 → ∀ m : ℕ, 0 < m → a (m * n) = 0) ∧
    (∀ n : ℕ, 0 < n → ∀ c : ℕ, 0 < c → c ∣ a n → a (c * n) = a n / c)

/-- Open part: claim (3), the conjecture comparing A275337 and A275412. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → b n = 0 → a n = 0

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a275412.main := by
  intro h1 h2
  exact ⟨h1.1, h1.2, h2⟩

end OMA.R_oeis_a275412_R1

