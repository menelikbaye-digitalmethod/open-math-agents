import Mathlib

/-!
# Finding a polynomial null vector modulo an ideal

Source: https://mathoverflow.net/questions/153865
Credit: @marcusbuffett

We require the vector to be nonzero modulo the proper ideal. Enumerate
tuples of integer polynomials in the entries of the input matrix, evaluate
each tuple, and test ideal membership. The first successful test terminates
whenever membership is decidable. The coefficient field need not be
countable: only the integer-polynomial expressions are enumerated.
-/

namespace OMA.S_mo_153865

open Matrix MvPolynomial

abbrev Expressions (n : ℕ) := Fin n → MvPolynomial (Fin n × Fin n) ℤ

theorem main : ∀ (K : Type) [Field K] (d n : ℕ) (I : Ideal (MvPolynomial (Fin d) K))
    (M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin d) K)), I ≠ ⊤ → M.det ∈ I →
    let ev := MvPolynomial.eval₂Hom (Int.castRingHom _) (fun ij : Fin n × Fin n => M ij.1 ij.2)
    let good := fun w : Expressions n =>
      (∃ i, ev (w i) ∉ I) ∧ ∀ i, (M *ᵥ (ev ∘ w)) i ∈ I
    (∃ enum : ℕ → Expressions n, Function.Surjective enum) ∧
    ∀ enum : ℕ → Expressions n, Function.Surjective enum →
      ∃ k, good (enum k) ∧ ∀ l < k, ¬ good (enum l) := by sorry

end OMA.S_mo_153865
