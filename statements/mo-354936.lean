import Mathlib

/-!
# Partitioning a given set into root set of two polynomials or non zero set of two polynomials simultaneously

Source: https://mathoverflow.net/questions/354936
Credit: @marcusbuffett
-/

open Finset

namespace OMA.S_mo_354936

def compatible {p q n m : ℕ} (u : Fin n → ZMod p) (v : Fin m → ZMod q)
    (i : Fin n ⊕ Fin m) (x : ℤ) : Prop :=
  i.elim (fun j => (x : ZMod p) = u j) (fun j => (x : ZMod q) = v j)

noncomputable def choices {p q n m : ℕ} (A : Finset ℤ)
    (u : Fin n → ZMod p) (v : Fin m → ZMod q) (i : Fin n ⊕ Fin m) : Finset A := by
  classical
  exact univ.filter (fun x : A => compatible u v i x.val)

/-- Test residue tuples that give the requested zero or nonzero evaluations
and apply Hall's condition to their allowable integer representatives.
This gives a criterion for both simultaneous vanishing and simultaneous
nonvanishing, retaining the order of the arguments to each polynomial. -/
theorem main :
    ∀ (p q n m : ℕ), p.Prime → q.Prime → p < q →
    ∀ (A : Finset ℤ), A.card = n + m →
    ∀ (P : MvPolynomial (Fin n) (ZMod p)) (Q : MvPolynomial (Fin m) (ZMod q))
      (vanish : Bool),
      ((∃ d : (Fin n ⊕ Fin m) ≃ A,
        ((MvPolynomial.eval (fun i => ((d (.inl i)).val : ZMod p)) P = 0) ↔ vanish = true) ∧
        ((MvPolynomial.eval (fun i => ((d (.inr i)).val : ZMod q)) Q = 0) ↔ vanish = true)) ↔
      (∃ (u : Fin n → ZMod p) (v : Fin m → ZMod q),
        ((MvPolynomial.eval u P = 0) ↔ vanish = true) ∧
        ((MvPolynomial.eval v Q = 0) ↔ vanish = true) ∧
        ∀ S : Finset (Fin n ⊕ Fin m), S.card ≤ (S.biUnion (choices A u v)).card)) := by
  sorry

end OMA.S_mo_354936
