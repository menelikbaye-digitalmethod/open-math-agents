import Mathlib

/-!
# Contractible polynomial inverse images in three-space

Ali Taghavi asks whether two real polynomials in three variables have
contractible inverse images of open subsets of the line that are not
homeomorphic to one another. The open subsets are arbitrary, as the author
clarified in the comments.
https://mathoverflow.net/questions/477961

The existence formulation follows the question as asked. A negative answer
would amount to proving its negation.
-/

namespace OMA.S_mo_477961

/-- The polynomial is evaluated on triples of real coordinates.
The subtype of this set carries the subspace topology from real three-space. -/
def region (P : MvPolynomial (Fin 3) ℝ) (U : Set ℝ) : Set (Fin 3 → ℝ) :=
  (fun x ↦ MvPolynomial.eval x P) ⁻¹' U

theorem main :
    ∃ (H G : MvPolynomial (Fin 3) ℝ) (U V : Set ℝ),
      IsOpen U ∧ IsOpen V ∧
      ContractibleSpace (region H U) ∧ ContractibleSpace (region G V) ∧
      ¬ Nonempty (region H U ≃ₜ region G V) := by
  sorry

end OMA.S_mo_477961
