import Mathlib

/-!
# OEIS A001171: a conjectured holonomic recurrence for the pq-coefficient of E tr((XᵀX)^n)

Source: https://oeis.org/A001171
Let `X` be a `p × q` rectangular matrix with random Gaussian entries. Expand `E(tr (Xᵀ X)^n)` as
a polynomial in `p` and `q` for fixed `n`; `a(n)` is the coefficient of the least significant
term. (Also the number of types of sequential `n`-swap moves for the traveling salesman problem.)
Offset 1, terms 1, 1, 4, 20, 148, 1348, 15104, 198144, ...
Conjecture (Vaclav Kotesovec, Aug 07 2013), for `n ≥ 5`:
`(n+1)*a(n) = -(4*n-1)*a(n-1) + (5*n^3 - 16*n^2 + 13*n - 1)*a(n-2)
  + (10*n^3 - 68*n^2 + 150*n - 107)*a(n-3) - (n-4)*(n-2)^2*(2*n-7)^2*a(n-4)`.

Conventions. The entries of `X` are independent real standard Gaussians (the reference is
Hanlon, Stanley and Stembridge; the real case is the one that gives `a(2) = 1`). Write
`tr (Xᵀ X)^n = ∑ ∏_{s < n} X_{i_s j_s} X_{i_s j_(s+1)}` over `i ∈ [p]^n`, `j ∈ [q]^n`, indices
of `j` mod `n`: `2n` factors (slots), slot `2s` is `X_{i_s j_s}` and slot `2s+1` is
`X_{i_s j_(s+1)}`. By Wick's (Isserlis') formula the expectation is a sum over the perfect
matchings `M` of the `2n` slots, each matched pair forcing equal row indices and equal column
indices, so `E tr (Xᵀ X)^n = ∑_M p^(r(M)) q^(c(M))`, where `r(M)` and `c(M)` are the numbers of
classes of the row and column indices under these identifications. Every monomial is divisible
by `pq`, so the least significant term is the `pq` term and `a(n)` is the number of matchings
with `r(M) = c(M) = 1`. Here a matching is a fixed-point-free involution of `Fin (2n)`, and
`r(M) = 1` (resp. `c(M) = 1`) says that the graph on the `n` row (resp. column) indices joining
the indices of matched slots is connected. This count reproduces `a(1..7) = 1, 1, 4, 20, 148,
1348, 15104`. The recurrence is stated in `ℤ`.

-- Credit: @Robertboy18 (agent: Claude Code, model claude-opus-5-5)
-/

namespace OMA.S_oeis_a001171

/-- The row index `i_s` carried by slot `t` (slots `2s` and `2s+1` carry `i_s`). -/
def rowOf (n : ℕ) (t : Fin (2 * n)) : Fin n :=
  ⟨t.val / 2, by have := t.isLt; omega⟩

/-- The column index carried by slot `t`: `j_s` for slot `2s`, `j_(s+1 mod n)` for slot `2s+1`. -/
def colOf (n : ℕ) (t : Fin (2 * n)) : Fin n :=
  if t.val % 2 = 0 then ⟨t.val / 2, by have := t.isLt; omega⟩
  else ⟨(t.val / 2 + 1) % n, Nat.mod_lt _ (by have := t.isLt; omega)⟩

/-- `M` is a perfect matching of the slots: a fixed-point-free involution. -/
def IsMatching {m : ℕ} (M : Equiv.Perm (Fin m)) : Prop :=
  ∀ t : Fin m, M (M t) = t ∧ M t ≠ t

/-- The graph on the row indices joining the row indices of matched slots. -/
def rowGraph (n : ℕ) (M : Equiv.Perm (Fin (2 * n))) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel (fun u v => ∃ t : Fin (2 * n), rowOf n t = u ∧ rowOf n (M t) = v)

/-- The graph on the column indices joining the column indices of matched slots. -/
def colGraph (n : ℕ) (M : Equiv.Perm (Fin (2 * n))) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel (fun u v => ∃ t : Fin (2 * n), colOf n t = u ∧ colOf n (M t) = v)

/-- A001171: the number of perfect matchings of the `2n` slots that identify all row indices
and all column indices, i.e. the coefficient of `pq` in `E tr (Xᵀ X)^n`. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.card {M : Equiv.Perm (Fin (2 * n)) //
    IsMatching M ∧ (rowGraph n M).Connected ∧ (colGraph n M).Connected}

theorem main :
    ∀ n : ℕ, 5 ≤ n →
      ((n : ℤ) + 1) * (a n : ℤ) =
        -(4 * (n : ℤ) - 1) * (a (n - 1) : ℤ)
        + (5 * (n : ℤ) ^ 3 - 16 * (n : ℤ) ^ 2 + 13 * (n : ℤ) - 1) * (a (n - 2) : ℤ)
        + (10 * (n : ℤ) ^ 3 - 68 * (n : ℤ) ^ 2 + 150 * (n : ℤ) - 107) * (a (n - 3) : ℤ)
        - ((n : ℤ) - 4) * ((n : ℤ) - 2) ^ 2 * (2 * (n : ℤ) - 7) ^ 2 * (a (n - 4) : ℤ) := by
  sorry

end OMA.S_oeis_a001171
