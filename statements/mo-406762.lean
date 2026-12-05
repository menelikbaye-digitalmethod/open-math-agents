import Mathlib

/-!
# New identity for sum over Young diagrams of the symmetric group

Source: https://mathoverflow.net/questions/406762
Credit: @zarnab222-dev

The question asks about the identity: sum over partitions tau of r of d(tau)^2 times
prod over i of (N+i)^(t_i^r) equals r! N^r, where d(tau) is the dimension of the irreducible
representation of S_r indexed by tau and the product runs over the cells of the Young diagram
of tau, a cell in row i and column j contributing the factor N + j - i (its content).
This states the case r <= 10 of the identity, for every integer N (both sides are
polynomials in N). Conventions: partitions of r are listed as weakly decreasing lists of
positive parts (`partitions r`), rows and columns are indexed from 0, and d(tau) is given by
the hook length formula r! / (product of hook lengths).
-/

namespace OMA.S_mo_406762

/-- Partitions of `n` with all parts at most `m`, as weakly decreasing lists; `f` is fuel. -/
def partsAux : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, n, _ => if n = 0 then [[]] else []
  | f + 1, n, m =>
    if n = 0 then [[]] else
      (List.range (min m n)).flatMap
        (fun k => (partsAux f (n - (k + 1)) (k + 1)).map (fun t => (k + 1) :: t))

/-- All partitions of `n`, as weakly decreasing lists of positive parts. -/
def partitions (n : ℕ) : List (List ℕ) := partsAux n n n

/-- Hook lengths of the cells of the Young diagram of `t` (rows `i`, columns `j`, from 0). -/
def hooks (t : List ℕ) : List ℕ :=
  (List.range t.length).flatMap (fun i =>
    (List.range (t.getD i 0)).map (fun j =>
      t.getD i 0 - j + t.countP (fun x => decide (j < x)) - i - 1))

/-- Dimension of the irreducible representation of `S_r` indexed by `t` (hook length formula). -/
def dim (t : List ℕ) : ℕ := t.sum.factorial / (hooks t).prod

/-- Contents `j - i` of the cells of the Young diagram of `t`. -/
def contents (t : List ℕ) : List ℤ :=
  (List.range t.length).flatMap (fun i =>
    (List.range (t.getD i 0)).map (fun j => (j : ℤ) - i))

theorem main : ∀ r ≤ 10, ∀ N : ℤ,
    ((partitions r).map (fun t => ((dim t : ℤ)) ^ 2 * ((contents t).map (fun c => N + c)).prod)).sum
      = (r.factorial : ℤ) * N ^ r := by
  sorry

end OMA.S_mo_406762
