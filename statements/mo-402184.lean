import Mathlib
/-! # Justification for the definition of equivariant curvature
Source: https://mathoverflow.net/questions/402184

Algebraic Cartan model: `A` and `V` stand for scalar and bundle-valued
forms, `w` is wedge multiplication, and `H p` recognizes homogeneous
scalar forms of parity `p` (the index is read modulo two).
`D`, `C`, `i`, `j` are the exterior differential, superconnection, and
the two contractions. `L` and `K` are the Lie derivatives on the two
spaces. The hypotheses are the ordinary Cartan identities and the
Leibniz rules for the original operators. Parameter-dependent forms need
not be polynomial for the identities to hold, so in particular they
hold for polynomial forms. On invariant scalar forms the infinitesimal
condition is `L X (α X) = 0`, since the adjoint flow of `X` fixes `X`.
-/
namespace OMA.S_mo_402184

theorem main :
    ∀ {A V g : Type*} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup V] [Module ℂ V]
    (w : A →ₗ[ℂ] V →ₗ[ℂ] V) (H : ℕ → A → Prop)
    (D : A →ₗ[ℂ] A) (C : V →ₗ[ℂ] V)
    (i L : g → A →ₗ[ℂ] A) (j K : g → V →ₗ[ℂ] V),
    (∀ p a b, H p a → H p b → H p (a - b)) →
    (∀ p a, H p a → H (p+1) (D a)) →
    (∀ X p a, H p a → H (p+1) (i X a)) →
    (∀ p a v, H p a →
      C (w a v) = w (D a) v + (-1 : ℂ)^p • w a (C v)) →
    (∀ X p a v, H p a →
      j X (w a v) = w (i X a) v + (-1 : ℂ)^p • w a (j X v)) →
    (∀ X a v, K X (w a v) = w (L X a) v + w a (K X v)) →
    (∀ a, D (D a) = 0) →
    (∀ X a, i X (i X a) = 0) →
    (∀ X a, L X a = D (i X a) + i X (D a)) →
    (∀ X v, j X (j X v) = 0) →
    let dg := fun (α : g → A) X => (D - i X) (α X)
    let cg := fun (θ : g → V) X => (C - j X) (θ X)
    let curv := fun (θ : g → V) X => cg (cg θ) X + K X (θ X)
    (∀ α X, dg (dg α) X = -L X (α X)) ∧
    (∀ α, (∀ X, L X (α X) = 0) → dg (dg α) = 0) ∧
    (∀ θ X, curv θ X = C (C (θ X)) +
      (K X (θ X) - (C (j X (θ X)) + j X (C (θ X))))) ∧
    (∀ p (α : g → A) (θ : g → V), (∀ X, H p (α X)) →
      cg (fun X => w (α X) (θ X)) = (fun X =>
        w (dg α X) (θ X) + (-1 : ℂ)^p • w (α X) (cg θ X))) ∧
    (∀ p (α : g → A) (θ : g → V), (∀ X, H p (α X)) →
      curv (fun X => w (α X) (θ X)) = (fun X => w (α X) (curv θ X))) := by
  sorry
end OMA.S_mo_402184
