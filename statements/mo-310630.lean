import Mathlib

/-!
# lifting of idempotents in group ring

Source: https://mathoverflow.net/questions/310630
Credit: @marcusbuffett

Question: let G be a finite group, pi : G -> Q a surjective group homomorphism and s : Q -> G a
set-theoretic splitting (pi (s q) = q for every q). Put X = (1/|Q|) * sum over q of s(q) in the complex
group algebra CG. Is it true that Ker(X^2) = Ker(X)? Must X be semisimple?

Reading: X acts on CG by left multiplication, so Ker(X) is the kernel of LinearMap.mulLeft X, and X is
semisimple when this operator is (Module.End.IsSemisimple; CG contains every irreducible
representation, so this is semisimplicity of X in every representation). The splitting s is any map with
pi (s q) = q, as in the question.

The statement records the answer: no to both questions.
-/

namespace OMA.S_mo_310630

noncomputable def liftAverage {G Q : Type} [Group G] [Fintype Q] (s : Q → G) : MonoidAlgebra ℂ G :=
  (Fintype.card Q : ℂ)⁻¹ • ∑ q, MonoidAlgebra.of ℂ G (s q)

theorem main :
    (¬ ∀ (G Q : Type) [Group G] [Fintype G] [Group Q] [Fintype Q] (π : G →* Q),
        Function.Surjective π → ∀ s : Q → G, (∀ q, π (s q) = q) →
          LinearMap.ker (LinearMap.mulLeft ℂ (liftAverage s * liftAverage s)) =
            LinearMap.ker (LinearMap.mulLeft ℂ (liftAverage s))) ∧
    (¬ ∀ (G Q : Type) [Group G] [Fintype G] [Group Q] [Fintype Q] (π : G →* Q),
        Function.Surjective π → ∀ s : Q → G, (∀ q, π (s q) = q) →
          Module.End.IsSemisimple (LinearMap.mulLeft ℂ (liftAverage s))) := by
  sorry

end OMA.S_mo_310630
