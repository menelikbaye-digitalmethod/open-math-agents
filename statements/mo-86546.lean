import Mathlib

/-!
# Generating function related to 2-residues of partitions

Source: https://mathoverflow.net/questions/86546
Credit: @zarnab222-dev

The source asserts that P(xy)^2/(1-x) * sum over k in Z of (2k+1) x^(k^2) y^(k^2+k) is the
generating function sum over partitions lambda of a_0(lambda) x^(c_0(lambda)) y^(c_1(lambda)),
where c_i counts the nodes of the Young diagram of 2-residue i and a_i its addable nodes of
2-residue i, and P is the partition generating function. This states the identity for every
coefficient x^a y^b with a + b <= 12. The coefficient of x^a y^b on the product side is
sum over integers k with k^2 + k <= b and b - a <= k of (2k+1) p2(b - k^2 - k), where p2(m)
is the coefficient of t^m in P(t)^2 (the factor 1/(1-x) supplies x^(a-b+k)).
Conventions: partitions are weakly decreasing lists, the node in row i, column j (from 0) has
2-residue (j - i) mod 2 = (i + j) mod 2, and the addable nodes are (i, lambda_i) for the rows
i <= length with i = 0 or lambda_(i-1) > lambda_i.
-/

namespace OMA.S_mo_86546

/-- Partitions of `n` with all parts at most `m`, as weakly decreasing lists; `f` is fuel. -/
def partsAux : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, n, _ => if n = 0 then [[]] else []
  | f + 1, n, m =>
    if n = 0 then [[]] else
      (List.range (min m n)).flatMap
        (fun k => (partsAux f (n - (k + 1)) (k + 1)).map (fun t => (k + 1) :: t))

/-- All partitions of `n`, as weakly decreasing lists of positive parts. -/
def partitions (n : ℕ) : List (List ℕ) := partsAux n n n

/-- Number of nodes of the Young diagram of `t` with 2-residue `r`. -/
def cRes (r : ℕ) (t : List ℕ) : ℕ :=
  ((List.range t.length).map (fun i =>
    ((List.range (t.getD i 0)).filter (fun j => (i + j) % 2 = r)).length)).sum

/-- Number of addable nodes of `t` with 2-residue `0`. -/
def a0 (t : List ℕ) : ℕ :=
  ((List.range (t.length + 1)).filter (fun i =>
    (i = 0 ∨ t.getD i 0 < t.getD (i - 1) 0) ∧ (i + t.getD i 0) % 2 = 0)).length

/-- `p2 m`: the coefficient of `t^m` in `P(t)^2`, the number of pairs of partitions of total size `m`. -/
def p2 (m : ℕ) : ℕ :=
  ((List.range (m + 1)).map (fun i => (partitions i).length * (partitions (m - i)).length)).sum

/-- Coefficient of `x^a y^b` in `P(xy)^2/(1-x) * sum_k (2k+1) x^(k^2) y^(k^2+k)`. -/
noncomputable def rhsCoeff (a b : ℕ) : ℤ :=
  ∑ k ∈ Finset.Icc (-(b : ℤ) - 1) (b : ℤ),
    if k ^ 2 + k ≤ (b : ℤ) ∧ (b : ℤ) - a ≤ k then (2 * k + 1) * (p2 ((b : ℤ) - k ^ 2 - k).toNat : ℤ)
    else 0

theorem main : ∀ a b : ℕ, a + b ≤ 12 →
    ((((partitions (a + b)).filter (fun t => cRes 0 t = a ∧ cRes 1 t = b)).map a0).sum : ℤ)
      = rhsCoeff a b := by
  sorry

end OMA.S_mo_86546
