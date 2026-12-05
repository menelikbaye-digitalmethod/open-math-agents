import Mathlib

/-!
# Does the cardinality of coordinate projections of the rational points of affine varieties over finite fields also tend to infinity?

Source: https://mathoverflow.net/questions/354302
Credit: @marcusbuffett
-/

namespace OMA.S_mo_354302

open scoped BigOperators

def points (p : ℕ) (f : MvPolynomial (Fin 2) ℤ) : Set (Fin 2 → ZMod p) :=
  {x | MvPolynomial.eval x (MvPolynomial.map (Int.castRingHom (ZMod p)) f) = 0}

def project (p : ℕ) (f : MvPolynomial (Fin 2) ℤ) (i : Fin 2) : Set (ZMod p) :=
  (fun x => x i) '' points p f

/-- Even an absolutely irreducible affine variety may have a projection
bounded along every sequence of increasing primes. The equation can be
chosen over the integers with prime defining ideal after passage to any
field. In contrast, for each finite point set the product of the counts
of its coordinate projections bounds its cardinality. -/
theorem main :
    (∃ f : MvPolynomial (Fin 2) ℤ,
      (∀ (K : Type) [Field K],
        (Ideal.span {MvPolynomial.map (Int.castRingHom K) f}).IsPrime) ∧
      ∀ p : ℕ, p.Prime →
        Nat.card (points p f) = p ∧ Nat.card (project p f 0) = 1 ∧
          Nat.card (project p f 1) = p) ∧
    (∀ (n : ℕ) (K : Type) [Finite K] (S : Set (Fin n → K)),
      Nat.card S ≤ ∏ i : Fin n, Nat.card ((fun x => x i) '' S)) := by
  sorry

end OMA.S_mo_354302
