import Mathlib

/-!
# Irreducible Banach modules and countably incomplete ultrapowers

Source: https://mathoverflow.net/questions/297860
Credit: @joaonevess

The question asks: “Let E be an irreducible Banach A-module, for a Banach algebra A.
[…] Is it possible to find a countably incomplete ultra filter U such that
(E)_U becomes an irreducible Banach (A)_U-module?”

A and E are complete normed spaces over a real or complex scalar field. A is
a normed algebra, with a unit optional. A bounded algebra homomorphism into
the continuous linear endomorphisms gives the bounded bilinear module action.
Following the answer's reading, irreducibility is algebraic for a nonzero
module, with the orbit of each nonzero vector equal to the whole module.
Countable incompleteness means that a countable family of members of U
has intersection outside U. The index type and ultrafilter are existential.

The Banach ultrapower is modeled using its bounded representatives.
The class of x is nonzero exactly when its norm does not tend to zero along
U. Equality of an orbit element [a] • [x] to a target [y] means that the
norm of the coordinatewise difference tends to zero along U. This expresses
the same algebraic orbit condition in the ultrapower.

The posted answer reduces the problem to a uniform factorization question.
The disproof supplies a weighted operator algebra where the factorization
fails. The scratch proof verifies the unit norms of its coordinate vectors
and the effect of the diagonal weight on every such vector.
-/

namespace OMA.S_mo_297860

open Filter
open scoped Topology

universe u

def CountablyIncomplete {ι : Type u} (U : Ultrafilter ι) : Prop :=
  ∃ s : ℕ → Set ι, (∀ n, s n ∈ (U : Filter ι)) ∧ (⋂ n, s n) ∉ (U : Filter ι)

def NormBounded {ι : Type u} {V : Type*} [Norm V] (f : ι → V) : Prop :=
  ∃ C : ℝ, ∀ i, ‖f i‖ ≤ C

def IrreducibleAction {A E : Type} [Zero E] (act : A → E → E) : Prop :=
  ∀ x : E, x ≠ 0 → ∀ y : E, ∃ a : A, act a x = y

def IrreducibleUltrapower {ι : Type u} (U : Ultrafilter ι) {A E : Type}
    [Norm A] [NormedAddCommGroup E] (act : A → E → E) : Prop :=
  ∀ x : ι → E, NormBounded x → ¬ Tendsto (fun i => ‖x i‖) (U : Filter ι) (𝓝 0) →
    ∀ y : ι → E, NormBounded y →
      ∃ a : ι → A, NormBounded a ∧
        Tendsto (fun i => ‖act (a i) (x i) - y i‖) (U : Filter ι) (𝓝 0)

theorem main :
    ∀ (𝕜 A E : Type) [RCLike 𝕜] [NonUnitalNormedRing A] [NormedSpace 𝕜 A]
      [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A]
      [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] [Nontrivial E]
      (act : A →ₙₐ[𝕜] (E →L[𝕜] E)),
      (∃ C : ℝ, ∀ a : A, ∀ x : E, ‖act a x‖ ≤ C * ‖a‖ * ‖x‖) →
      IrreducibleAction (fun a x => act a x) →
        ∃ (ι : Type u) (U : Ultrafilter ι), CountablyIncomplete U ∧ IrreducibleUltrapower U (fun a x => act a x) := by
  sorry

end OMA.S_mo_297860
