import Mathlib

/-! Source: https://mathoverflow.net/questions/427719 -/

namespace OMA.S_mo_427719

open Finset Polynomial

/-- Partial exponential Bell polynomials, by marking the block containing
one distinguished element of the underlying set. -/
noncomputable def bell (a : ℕ → ℂ) (n k : ℕ) : ℂ :=
  if n = k then a 1 ^ n else
    match n, k with
    | n + 1, k + 1 =>
      ∑ j : Fin (n + 1), (n.choose j : ℂ) * a (j + 1) * bell a (n - j) k
    | _, _ => 0
termination_by n
decreasing_by omega

/-- Entries in column 1 of powers of the strictly lower triangular
part of the Bell array. -/
noncomputable def entry (a : ℕ → ℂ) : ℕ → ℕ → ℂ
  | 0, n => if n = 1 then 1 else 0
  | j + 1, n => ∑ k ∈ range n, bell a n k * entry a j k

noncomputable def binomialPolynomial (j : ℕ) : Polynomial ℂ :=
  C ((j.factorial : ℂ)⁻¹) * (descPochhammer ℤ j).map (Int.castRingHom ℂ)

/-- For positive n use the differential operator P(n) times the first
derivative, and use the identity at n = 0. The auxiliary P(0) is zero
because the identity operator is absent from the positive-index recurrence.
The displayed formula gives every coefficient by a finite sum. -/
theorem main : ∀ a : ℕ → ℂ, a 1 = 1 →
    ∃ P : ℕ → Polynomial ℂ,
      (∀ n, P n = ∑ j ∈ range n, C (entry a j n) * binomialPolynomial j) ∧
      P 1 = 1 ∧
      (∀ n, 1 < n → (P n).eval 0 = 0) ∧
      (∀ n, (P n).natDegree ≤ n - 1) ∧
      ∀ n, 0 < n → ∀ x : ℂ,
        (P n).eval (x + 1) = (P n).eval x +
          ∑ k ∈ range n, bell a n k * (P k).eval x := by sorry

end OMA.S_mo_427719
