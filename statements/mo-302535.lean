import Mathlib

/-!
# A finite multinomial formula for a Grassmannian intersection number
Source: https://mathoverflow.net/questions/302535
Credit: @kieranhiett-maker

By the Schur alternant formula, the degree of σ_(2,2)^(2n) on Gr(4,2n+4)
is the coefficient of x^(2n+3,2n+2,2n+1,2n) in the product of the
Vandermonde and s_(2,2)^(2n). The four entries of a tableau are read
row by row, using the alphabet 0,1,2,3. The right side uses only finite
integer sums and multinomial coefficients.
-/
namespace OMA.S_mo_302535
open Finset MvPolynomial
noncomputable section

abbrev Exponent := Fin 4 →₀ ℕ
abbrev Tableau := {t : Fin 4 → Fin 4 //
  t 0 ≤ t 1 ∧ t 2 ≤ t 3 ∧ t 0 < t 2 ∧ t 1 < t 3}

def weight (t : Tableau) : Exponent :=
  ∑ j, Finsupp.single (t.val j) 1

def schur : MvPolynomial (Fin 4) ℕ :=
  ∑ t : Tableau, monomial (weight t) 1

def staircase (p : Equiv.Perm (Fin 4)) : Exponent :=
  ∑ i, Finsupp.single i (3 - (p i).val)

def target (n : ℕ) : Exponent :=
  ∑ i, Finsupp.single i (2 * n + (3 - i.val))

def degree (n : ℕ) : ℤ :=
  ∑ p : Equiv.Perm (Fin 4), (Equiv.Perm.sign p : ℤ) *
    ((coeff (target n) (monomial (staircase p) 1 * schur ^ (2*n)) : ℕ) : ℤ)

def count (n : ℕ) (p : Equiv.Perm (Fin 4)) : ℕ :=
  ∑ k ∈ piAntidiag (univ : Finset Tableau) (2*n),
    if staircase p + (∑ t, k t • weight t) = target n
    then Nat.multinomial univ k else 0

theorem main : ∀ n : ℕ, degree n =
    ∑ p : Equiv.Perm (Fin 4), (Equiv.Perm.sign p : ℤ) * (count n p : ℤ) := by
  sorry

end
end OMA.S_mo_302535
