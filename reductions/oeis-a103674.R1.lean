import OMAStatements.S_oeis_a103674

-- Reduction oeis-a103674.R1 of A103674: If in binary representation n! contains 6! then 1 else 0.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range 802 < n ≤ 1500 (checkable by `decide +kernel` in chunks);
-- H2 is the open tail n > 1500.

namespace OMA.R_oeis_a103674_R1

/-- Finite range: the binary digits of `6! = 720` occur in those of `n!` for `802 < n ≤ 1500`. -/
def H1 : Prop :=
  ∀ n : ℕ, 802 < n → n ≤ 1500 → (Nat.digits 2 720).reverse <:+: (Nat.digits 2 n.factorial).reverse

/-- Open tail: the same for every `n > 1500`. -/
def H2 : Prop :=
  ∀ n : ℕ, 1500 < n → (Nat.digits 2 720).reverse <:+: (Nat.digits 2 n.factorial).reverse

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a103674.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 1500
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a103674_R1
