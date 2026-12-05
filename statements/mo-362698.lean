import Mathlib

/-!
# Consequences of Littlewood-Richardson rule

Source: https://mathoverflow.net/questions/362698
Credit: @zarnab222-dev

The question quotes Deligne (Categories Tensorielles): Fix r and a partition lambda of n. For there
to exist n_1, ..., n_r of sum n such that [lambda : (n_1), ..., (n_r)] is nonzero, it is necessary
and sufficient that lambda has at most r rows. Here [lambda : (n_1), ..., (n_r)] is the multiplicity
of V_lambda in the tensor product of the V_(n_i).
This states that claim for n <= 6 and r <= 6.
Conventions: partitions are weakly decreasing lists of positive parts; n_1, ..., n_r are natural
numbers (zero allowed, V_(0) being the trivial representation). The decomposition of the tensor
product is computed by the Pieri rule: tensoring V_mu with V_(m) gives the sum of V_nu over the nu
obtained from mu by adding a horizontal strip of m cells (at most one new cell per column).
`pieri c` lists the constituents of the tensor product for the sequence c with repetition, so the
multiplicity of lambda is the number of times lambda occurs in that list.
-/

namespace OMA.S_mo_362698

/-- Partitions of `n` with all parts at most `m`, as weakly decreasing lists; `f` is fuel. -/
def partsAux : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, n, _ => if n = 0 then [[]] else []
  | f + 1, n, m =>
    if n = 0 then [[]] else
      (List.range (min m n)).flatMap
        (fun k => (partsAux f (n - (k + 1)) (k + 1)).map (fun t => (k + 1) :: t))

/-- All partitions of `n`, as weakly decreasing lists of positive parts. -/
def partitions (n : ℕ) : List (List ℕ) := partsAux n n n

/-- All shapes obtained from the shape `mu` by adding a horizontal strip of `m` cells. `prev` is
the old length of the row above the first row of `mu`: a row of old length `x` below a row of old
length `prev` may gain at most `prev - x` cells, and a new last row at most `prev` cells. -/
def stripAux : List ℕ → ℕ → ℕ → List (List ℕ)
  | [], prev, m => if m = 0 then [[]] else if m ≤ prev then [[m]] else []
  | x :: xs, prev, m =>
    (List.range (min (prev - x) m + 1)).flatMap (fun a =>
      (stripAux xs x (m - a)).map (fun t => (x + a) :: t))

/-- Pieri rule: the constituents of V_mu tensor V_(m), with repetition. -/
def pieriStep (mu : List ℕ) (m : ℕ) : List (List ℕ) := stripAux mu (mu.headD 0 + m) m

/-- Constituents of V_(c_1) tensor ... tensor V_(c_r), with repetition. -/
def pieri (c : List ℕ) : List (List ℕ) :=
  c.foldl (fun L m => L.flatMap (fun mu => pieriStep mu m)) [[]]

/-- Sequences of `r` natural numbers with sum `n`. -/
def comps : ℕ → ℕ → List (List ℕ)
  | n, 0 => if n = 0 then [[]] else []
  | n, r + 1 => (List.range (n + 1)).flatMap (fun k => (comps (n - k) r).map (fun t => k :: t))

theorem main : ∀ n ≤ 6, ∀ r ≤ 6, ∀ lam ∈ partitions n,
    ((∃ c ∈ comps n r, (pieri c).count lam ≠ 0) ↔ lam.length ≤ r) := by
  sorry

end OMA.S_mo_362698
