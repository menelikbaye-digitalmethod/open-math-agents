import OMAStatements.S_oeis_a394514

-- Reduction oeis-a394514.R1 of A394514: a(1) = 1, a(2) = 2; for n > 2, a(n) is the greatest unused number less than a(n-2) that shares a factor with a(n-1), else, if no s
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Split `BijOn` into the parts that hold by construction and the permutation conjecture.

* `H1` (provable): `a` maps `{n ≥ 1}` into `{m ≥ 1}` and is injective there. Every new term is
  unused and at least 2. In the fallback branch, the multiples of `a(n-1) ≥ 2` above every
  earlier term make the `sInf` set nonempty.
* `H2` (open): every positive integer occurs, the OEIS permutation conjecture.
-/

namespace OMA.R_oeis_a394514_R1

open OMA.S_oeis_a394514

/-- The terms are positive and pairwise distinct. -/
def H1 : Prop := Set.MapsTo a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} ∧ Set.InjOn a {n : ℕ | 1 ≤ n}

/-- Every positive integer occurs. -/
def H2 : Prop := Set.SurjOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m}

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a394514.main := fun h1 h2 => ⟨h1.1, h1.2, h2⟩

end OMA.R_oeis_a394514_R1
