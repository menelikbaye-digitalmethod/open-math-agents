import OMAStatements.S_oeis_a257314

-- Reduction oeis-a257314.R1 of A257314: a(1) = 18; a(2) = 19; for n > 2, a(n) is the smallest number of the form prime + 16 not already used which shares a factor with a(
-- Credit: @perturbedmuffin

/-!
Split the permutation conjecture into its provable part and its open part.

* `H1`: every `a(n) - 16` is prime and `n ↦ a(n) - 16` is injective. The greedy choice never
  fails: the latest term has an odd prime factor `q` (it is `p + 16` with `p` prime), and by
  Dirichlet's theorem there is a prime `p' ≡ -16 (mod q)` larger than every term used so far. So
  each new term is a genuine new value `prime + 16`.
* `H2`: every prime `p` occurs, i.e. `p + 16` is eventually chosen. This is the open
  EKG-type surjectivity.
-/

namespace OMA.R_oeis_a257314_R1

open OMA.S_oeis_a257314

/-- The provable part: the values are primes plus 16, without repetition. -/
def H1 : Prop :=
  (∀ n ≥ 1, Nat.Prime (a n - 16)) ∧ Set.InjOn (fun n => a n - 16) (Set.Ici 1)

/-- The open part: every prime occurs. -/
def H2 : Prop := ∀ p, Nat.Prime p → ∃ n ≥ 1, a n = p + 16

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a257314.main := by
  intro h1 h2
  exact ⟨h1.1, h1.2, h2⟩

end OMA.R_oeis_a257314_R1
