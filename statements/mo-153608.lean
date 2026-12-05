import Mathlib

/-! # Formal adjoint of covariant derivative on endomorphism bundle
https://mathoverflow.net/questions/153608

We use the algebra of forms underlying the geometric setting. `V` is the
space of all bundle-valued forms, `B` the space of endomorphism-valued
forms, and `U` the space of sections (degree-zero forms). `mul` is exterior
multiplication with application of the endomorphism coefficient. `S` and
`SB` are the complex-linear Hodge stars. `d` and `dB` model the (1,0)
connections. Only the graded Leibniz rule on sections is needed. The star
of a (p,q)-form has total degree 2*n-(p+q), hence the same parity.

The conclusion determines the adjoint endomorphism-valued form by its
action on arbitrary sections. Both terms in that action use the adjoint
on bundle-valued forms, not the connection on those forms.
-/
namespace OMA.S_mo_153608

theorem main :
    ∀ {U V B : Type*} [AddCommGroup U] [Module ℂ U]
      [AddCommGroup V] [Module ℂ V] [AddCommGroup B] [Module ℂ B]
      (ι : U →ₗ[ℂ] V) (mul : B →ₗ[ℂ] V →ₗ[ℂ] V)
      (S : V ≃ₗ[ℂ] V) (SB : B ≃ₗ[ℂ] B)
      (d : V →ₗ[ℂ] V) (dB : B →ₗ[ℂ] B)
      (p q : ℕ) (β : B),
    Function.Injective (fun b : B => (mul b).comp ι) →
    (∀ (b : B) (u : U), mul (SB b) (ι u) = S (mul b (ι u))) →
    (∀ u : U, mul (dB (SB β)) (ι u) =
      d (mul (SB β) (ι u)) - (-1 : ℂ) ^ (p + q) • mul (SB β) (d (ι u))) →
    ∀ (A : V →ₗ[ℂ] V), (∀ v, A v = - S (d (S v))) →
    ∃! b : B, ∀ u : U,
      b = - SB (dB (SB β)) ∧
      mul b (ι u) =
        A (mul β (ι u)) - (-1 : ℂ) ^ (p + q) •
          S (mul (SB β) (S.symm (A (S.symm (ι u))))) := by sorry

end OMA.S_mo_153608
