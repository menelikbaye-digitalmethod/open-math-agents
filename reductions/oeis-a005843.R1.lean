import OMAStatements.S_oeis_a005843

-- Reduction oeis-a005843.R1 of A005843: The nonnegative even numbers: a(n) = 2n.
-- Credit: @prathameshnium
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a005843: the two alternating-sum identities, and the Goldbach part

`main` is a conjunction of three conjectures from the entry. They are independent, so each part
is its own step.

* `H1`: Conjectures 1 and 2 (Desbiaux, as corrected by Fried): the closed form of the alternating
  partial sums S(n) and the identity A002378(n) - 2 * (2 * A008794(n+1)) = -S(n). Fried proves
  both in the note linked from the entry.
* `H2`: Conjecture 3 (Selcoe): for n > 2, A020482(n) and A002373(n) exist and
  a(n) = A020482(n) + A002373(n). This contains Goldbach's conjecture for every 2n >= 6.
-/

namespace OMA.R_oeis_a005843_R1

/-- Conjectures 1 and 2: the alternating-sum identities. -/
def H1 : Prop :=
  (∀ n : ℕ, 1 ≤ n →
    OMA.S_oeis_a005843.altSum n =
      (-1 : ℤ) ^ (n + 1) * (OMA.S_oeis_a005843.A052928 (n + 1) : ℤ)) ∧
  (∀ n : ℕ, 1 ≤ n →
    (OMA.S_oeis_a005843.A002378 n : ℤ) - 2 * (2 * (OMA.S_oeis_a005843.A008794 (n + 1) : ℤ)) =
      -OMA.S_oeis_a005843.altSum n)

/-- Conjecture 3: the Goldbach part. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 < n →
    ∃ g s : ℕ, IsGreatest (OMA.S_oeis_a005843.goldbachPrimes n) g ∧
      IsLeast (OMA.S_oeis_a005843.oddGoldbachPrimes n) s ∧
      OMA.S_oeis_a005843.a n = g + s

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a005843.main := by
  intro h1 h2
  exact ⟨h1.1, h1.2, h2⟩

end OMA.R_oeis_a005843_R1
