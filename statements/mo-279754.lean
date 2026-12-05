import Mathlib

/-!
# Permanent of the symmetric group

Source: https://mathoverflow.net/questions/279754
Credit: @zarnab222-dev

The asker defines the permanent of an algebra as the permanent of its Cartan matrix and reports:
for the representation-finite block A of a Schur algebra with n simple modules the permanents give
A001333 (numerators of the continued fraction convergents of sqrt 2: 1, 1, 3, 7, 17, 41, ...), and
for the corresponding symmetric group block B = eAe they give A000129 (Pell numbers 0, 1, 2, 5, 12, ...).
This states both observations for 2 <= n <= 6.
Conventions: A is the algebra of section 6.1 of arXiv 1607.05965 (the source's reference): quiver
1 - 2 - ... - n with arrows a_i : i -> i+1, b_i : i+1 -> i and relations b_(n-1)a_(n-1) = 0,
b_(i-1)a_(i-1) = a_i b_i, a_(i-1)a_i = 0, b_i b_(i-1) = 0. Its projectives have composition factors
P_1 = (1,2,1), P_i = (i, i-1, i+1, i) for 1 < i < n and P_n = (n, n-1), so its Cartan matrix is
tridiagonal with diagonal (2, ..., 2, 1) and ones beside the diagonal (`cartanA n`). B is the
Brauer line algebra with n - 1 simple modules, whose Cartan matrix is tridiagonal with diagonal
entries 2 and ones beside the diagonal (`cartanB (n - 1)`). Index i of Fin n stands for vertex i + 1.
A001333 and A000129 are given by their recurrences u(m+2) = 2u(m+1) + u(m).
-/

namespace OMA.S_mo_279754

/-- Cartan matrix of the representation-finite Schur algebra block with `n` simple modules. -/
def cartanA (n : ℕ) : Matrix (Fin n) (Fin n) ℕ := fun i j =>
  if i = j then (if i.val + 1 = n then 1 else 2)
  else if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1 else 0

/-- Cartan matrix of the Brauer line algebra with `m` simple modules (multiplicity one). -/
def cartanB (m : ℕ) : Matrix (Fin m) (Fin m) ℕ := fun i j =>
  if i = j then 2
  else if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1 else 0

/-- OEIS A001333: 1, 1, 3, 7, 17, 41, ... -/
def a001333 : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | m + 2 => 2 * a001333 (m + 1) + a001333 m

/-- OEIS A000129 (Pell numbers): 0, 1, 2, 5, 12, 29, ... -/
def pell : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | m + 2 => 2 * pell (m + 1) + pell m

theorem main : ∀ n ∈ Finset.Icc 2 6,
    (cartanA n).permanent = a001333 n ∧ (cartanB (n - 1)).permanent = pell n := by
  sorry

end OMA.S_mo_279754
