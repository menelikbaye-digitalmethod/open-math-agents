import Mathlib

/-!
# Iterated adjoint action on decorated generators

Vidas Regelskis and Bart Vlaar, *Quasitriangular coideal subalgebras of
U_q(g) in terms of generalized Satake diagrams*, Lemma A.1.
https://arxiv.org/abs/1807.02388

For a node in the decoration X, the generator b is the unchanged
negative Chevalley generator. The automorphism fixes these generators
by (2.12), so its action commutes with their iterated adjoint actions.
The two cases in (A.1) are encoded by the same conditional as (3.1).
-/

namespace OMA.S_arxiv_1807_02388

def decoratedGenerator {I L : Type*} [LieRing L] [LieAlgebra ℂ L]
    (X : Set I) [DecidablePred (· ∈ X)] (f : I → L)
    (θ : L ≃ₗ⁅ℂ⁆ L) (γ : {i // i ∉ X} → ℂ) (j : I) : L :=
  if hj : j ∈ X then f j else f j + γ ⟨j, hj⟩ • θ (f j)

theorem main :
    ∀ {I L : Type} [LieRing L] [LieAlgebra ℂ L]
      (X : Set I) [DecidablePred (· ∈ X)] (f : I → L)
      (θ : L ≃ₗ⁅ℂ⁆ L) (γ : {i // i ∉ X} → ℂ)
      (i j : I) (hi : i ∈ X) (hfix : θ (f i) = f i)
      (m : ℕ), 1 ≤ m →
      (fun x : L => ⁅decoratedGenerator X f θ γ i, x⁆)^[m]
        (decoratedGenerator X f θ γ j) =
        if hj : j ∈ X then (fun x : L => ⁅f i, x⁆)^[m] (f j)
        else (fun x : L => ⁅f i, x⁆)^[m] (f j) +
          γ ⟨j, hj⟩ • θ ((fun x : L => ⁅f i, x⁆)^[m] (f j)) := by
  sorry

end OMA.S_arxiv_1807_02388
