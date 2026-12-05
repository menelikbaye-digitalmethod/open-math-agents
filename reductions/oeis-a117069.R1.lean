import OMAStatements.S_oeis_a117069

-- Reduction oeis-a117069.R1 of A117069: Leading terms in rows obtained by repeatedly computing consecutive absolute differences, starting with the squares of prime number
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a117069: the first 300 rows, and the open tail

Pe's conjecture says that among the leading terms `a 1, ..., a n` of the absolute-difference table of the squares of
the primes, the primes always outnumber the composites. This splits it at `n = 300`.

* `H1` (finite, provable): the inequality for `1 ≤ n ≤ 300`. Rows `1` to `300` only involve the first `301` primes
  (all below `2000`), and their leading terms are odd and at most `669`, so the kernel can compute the table and the
  primality of each leading term. In this range `283` leading terms are prime and `17` are composite, and the margin
  is smallest (`1`) at `n = 1`.
* `H2` (the open tail): the inequality for every `n > 300`. Like Gilbreath's conjecture, it needs control of the
  leading terms of all difference rows, and no approach is known.

`main` combines them.
-/

namespace OMA.R_oeis_a117069_R1

/-- Pe's inequality for the first `300` rows. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 300 →
    ((Finset.Icc 1 n).filter (fun j => 1 < OMA.S_oeis_a117069.a j ∧
        ¬ (OMA.S_oeis_a117069.a j).Prime)).card <
      ((Finset.Icc 1 n).filter (fun j => (OMA.S_oeis_a117069.a j).Prime)).card

/-- Pe's inequality beyond row `300`. -/
def H2 : Prop :=
  ∀ n : ℕ, 300 < n →
    ((Finset.Icc 1 n).filter (fun j => 1 < OMA.S_oeis_a117069.a j ∧
        ¬ (OMA.S_oeis_a117069.a j).Prime)).card <
      ((Finset.Icc 1 n).filter (fun j => (OMA.S_oeis_a117069.a j).Prime)).card

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a117069.main := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 300
  · exact h1 n hn hle
  · exact h2 n (by omega)

end OMA.R_oeis_a117069_R1
