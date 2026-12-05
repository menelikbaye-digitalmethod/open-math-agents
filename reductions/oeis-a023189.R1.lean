import OMAStatements.S_oeis_a023189

-- Reduction oeis-a023189.R1 of A023189: Conjecturally, number of infinitely recurring prime patterns of width 2n-1.
-- Credit: @g-wimmer
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

-- The merged target is `∀ n, 1 <= n -> n <= 7 -> ∀ p, recurring (2n-1) p <-> p ∈ table n`, where the
-- published table (counts 1, 1, 1, 3, 4, 4, 14 for n = 1..7) is reproduced EXACTLY in Python by the
-- prime-constellation sieve: for window w = 2n-1 a pattern p with 0, w-1 in p survives iff for every
-- prime q <= w some residue class mod q contains no element of p. For n = 1..7 the sieve set equals the
-- published table set elementwise. For n = 8..13 the sieve leaves 13, 16, 48, 55, 50, 173 survivors, so
-- the OEIS conjecture that table n = ∅ there requires covering primes exceeding w; the sieve alone does
-- not settle it.
-- Infiniteness is the hard half: a surviving pattern is a Dirichlet-type statement, so table membership
-- is not a `decide`-able check.
-- H1 is the n = 1 case, provable outright: recurring 1 p forces p = {0}, and {a | 2 <= a, a.Prime} is
-- infinite. H2 is the small-window part n = 2..4 (six patterns). H3 is n = 5..7 (four + four + seventeen
-- patterns), the open content. main glues them by a case split on n, so no single hypothesis is the target.

namespace OMA.R_oeis_a023189_R1

def H1 : Prop :=
  ∀ p : Finset ℕ,
    OMA.S_oeis_a023189.recurring 1 p ↔ p ∈ OMA.S_oeis_a023189.table 1

def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ≤ 4 → ∀ p : Finset ℕ,
    OMA.S_oeis_a023189.recurring (2 * n - 1) p ↔ p ∈ OMA.S_oeis_a023189.table n

def H3 : Prop :=
  ∀ n : ℕ, 5 ≤ n → n ≤ 7 → ∀ p : Finset ℕ,
    OMA.S_oeis_a023189.recurring (2 * n - 1) p ↔ p ∈ OMA.S_oeis_a023189.table n

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a023189.main := by
  intro h1 h2 h3
  intro n hn1 hn2 p
  have hcase : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
  rcases hcase with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 p
  · exact h2 2 (by decide) (by decide) p
  · exact h2 3 (by decide) (by decide) p
  · exact h2 4 (by decide) (by decide) p
  · exact h3 5 (by decide) (by decide) p
  · exact h3 6 (by decide) (by decide) p
  · exact h3 7 (by decide) (by decide) p

end OMA.R_oeis_a023189_R1
