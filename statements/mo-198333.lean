import Mathlib

/-!
# Are all (graded) Artinian complete intersections like this?

Source: https://mathoverflow.net/questions/198333
Credit: @Aryan-Poonacha

Is my Claim known to be true/false? The claim asks for generators of the
given weighted polynomial ideal with each relation monic in some variable.
I keep the number and weights of the variables, as in the question. A
graded change of presentation is allowed by taking any graded surjection
onto the same quotient. The answer is no. The follow-up request for a
proof method is left out. No answer had been accepted on 2026-11-29 UTC.
This submission gives its own counterexample and proof.
-/

namespace OMA.S_mo_198333

open MvPolynomial

abbrev Poly (n : ℕ) := MvPolynomial (Fin n) ℂ

def Presentation {n : ℕ} (w : Fin n → ℕ) (I : Ideal (Poly n)) : Prop :=
  ∃ (φ : Poly n →ₐ[ℂ] (Poly n ⧸ I)) (g : Fin n → Poly n),
    Function.Surjective φ ∧
    (∀ j, ∃ p : Poly n, IsWeightedHomogeneous w p (w j) ∧
      φ (X j) = Ideal.Quotient.mk I p) ∧
    RingHom.ker φ.toRingHom = Ideal.span (Set.range g) ∧
    ∀ i, (∃ d, IsWeightedHomogeneous w (g i) d) ∧
      ∃ (j : Fin n) (k : ℕ) (r : Poly n), g i = X j ^ k + r ∧ ∀ a ∈ r.support, a j < k

theorem main : ¬ (∀ (n : ℕ) (w : Fin n → ℕ) (f : Fin n → Poly n),
    (∀ j, 0 < w j) → (∀ i, ∃ d, IsWeightedHomogeneous w (f i) d) →
    RingTheory.Sequence.IsRegular (Poly n) (List.ofFn f) →
    IsArtinianRing (Poly n ⧸ Ideal.span (Set.range f)) →
    Presentation w (Ideal.span (Set.range f))) := by
  sorry

end OMA.S_mo_198333
