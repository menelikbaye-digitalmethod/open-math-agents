import Mathlib

/-!
# Recursive formula for joint moments in free probability

Source: https://mathoverflow.net/questions/114805
Credit: @marcusbuffett

As in the source centering convention, the functional is normalized at one.
Expanding the product of centered variables gives a signed sum on proper
subwords of the original variables. For a nonalternating word, adjacent
letters from the same algebra are merged. These operations both shorten
the word, and the empty and singleton cases are marginal data.
-/

namespace OMA.S_mo_114805

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- A word records the subalgebra of each letter. -/
abbrev Word (A : Type*) := List (Fin 2 × A)

/-- The product keeps the order of the letters in the word. -/
def wordProduct (w : Word A) : A := (w.map Prod.snd).prod

/-- Free independence of the two subalgebras with respect to the functional. -/
def Free (φ : A →ₗ[ℂ] ℂ) (S : Fin 2 → Subalgebra ℂ A) : Prop :=
  ∀ w : Word A, w ≠ [] → w.IsChain (fun x y => x.1 ≠ y.1) →
    (∀ p ∈ w, p.2 ∈ S p.1 ∧ φ p.2 = 0) → φ (wordProduct w) = 0

/-- The signed terms of the centered expansion, with the full word omitted. -/
def properTerms (φ : A →ₗ[ℂ] ℂ) : Word A → List (ℂ × Word A)
  | [] => []
  | x :: xs =>
    (properTerms φ xs).map (fun p => (p.1, x :: p.2)) ++
      ((1, xs) :: properTerms φ xs).map (fun p => (-φ x.2 * p.1, p.2))

theorem main :
    ∀ {A : Type*} [Ring A] [Algebra ℂ A] (φ : A →ₗ[ℂ] ℂ)
      (S : Fin 2 → Subalgebra ℂ A), φ 1 = 1 → Free φ S →
      (∀ w : Word A, w ≠ [] → w.IsChain (fun x y => x.1 ≠ y.1) →
        (∀ p ∈ w, p.2 ∈ S p.1) →
        φ (wordProduct w) =
          -((properTerms φ w).map (fun p => p.1 * φ (wordProduct p.2))).sum) ∧
      (∀ (w : Word A) p, p ∈ properTerms φ w → p.2.length < w.length) ∧
      (∀ (u v : Word A) (i : Fin 2) (x y : A),
        φ (wordProduct (u ++ (i, x) :: (i, y) :: v)) =
          φ (wordProduct (u ++ (i, x * y) :: v))) := by
  sorry

end OMA.S_mo_114805
