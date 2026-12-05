import Mathlib

/-!
# An algebra isomorphic to `Mat_{n²}(A)` but not to `Mat_n(A)`

Source: https://mathoverflow.net/questions/481805
Credit: @petepp2

Is there an associative unital algebra `A` which is isomorphic to its own algebra of `n² × n²`
matrices `Mat_{n²}(A)`, but not isomorphic to its algebra of `n × n` matrices `Mat_n(A)`?

We state the positive answer, for algebras over a field and some `n ≥ 2` (for `n = 1` the two
conditions contradict each other).
-/

namespace OMA.S_mo_481805

/-- MathOverflow 481805: some algebra over a field satisfies `A ≅ Mat_{n²}(A)` but
`A ≇ Mat_n(A)` for some `n ≥ 2`. -/
theorem main : ∃ (n : ℕ) (k A : Type) (_ : Field k) (_ : Ring A) (_ : Algebra k A), 2 ≤ n ∧
    Nonempty (A ≃ₐ[k] Matrix (Fin (n ^ 2)) (Fin (n ^ 2)) A) ∧
    IsEmpty (A ≃ₐ[k] Matrix (Fin n) (Fin n) A) := by
  sorry

end OMA.S_mo_481805
