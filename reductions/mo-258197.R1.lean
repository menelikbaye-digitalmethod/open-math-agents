import OMAStatements.S_mo_258197

-- Reduction mo-258197.R1 of Claim in OEIS will give some results about Legendre's and Brocard's conjectures
-- Credit: @richardhazinski-create
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Split off the finite range: H1 is the statement for n ≤ 100, a finite computation
-- (explicit witnesses checked by a sound Boolean trial-division primality test); H2 is the open
-- part n > 100.

namespace OMA.R_mo_258197_R1

/-- The finite range `n ≤ 100`. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ≤ 100 →
    2 ≤ ((Finset.range n).filter fun i => (n ^ 2 - n + 1 + 2 * i).Prime).card

/-- The open part `n > 100`. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → 100 < n →
    2 ≤ ((Finset.range n).filter fun i => (n ^ 2 - n + 1 + 2 * i).Prime).card

theorem main : H1 → H2 → type_of% @OMA.S_mo_258197.main := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 100 n with hb | hb
  · exact h2 n hn hb
  · exact h1 n hn hb

end OMA.R_mo_258197_R1
