import Mathlib

/-!
# Equal input marginals need not control an output distribution
For independent fair binary inputs X₁,X₂, take Y₁=X₂, so X₁ and Y₁ have
identical laws and support. With g(a,b)=1 if a≠b and 0 otherwise,
g(X₁,X₂) is Bernoulli(1/2), whereas g(Y₁,X₂)=0 surely. Thus even total
variation distance can jump from zero to at least 1/2 without an assumption
that Y₁ is independent of the other inputs. Counts on four equiprobable
outcomes give this counterexample exactly.
Source: https://mathoverflow.net/questions/252390
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_252390

def outcomes : Finset (Fin 2 × Fin 2) := Finset.univ

def diff (a b : Fin 2) : ℕ := if a = b then 0 else 1

theorem main :
    (∀ a b : Fin 2, (outcomes.filter fun ω => ω.1=a ∧ ω.2=b).card = 1) ∧
    (∀ a : Fin 2, (outcomes.filter fun ω => ω.1=a).card =
                    (outcomes.filter fun ω => ω.2=a).card) ∧
    (outcomes.filter fun ω => diff ω.1 ω.2 = 1).card = 2 ∧
    (outcomes.filter fun ω => diff ω.2 ω.2 = 1).card = 0 := by sorry

end OMA.S_mo_252390