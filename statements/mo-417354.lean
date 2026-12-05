import Mathlib

/-!
# Field of definition for a representation and Brauer group

Source: https://mathoverflow.net/questions/417354
Credit: @xor2k

The question (MathOverflow 417354) reads:
  I wonder if the following logic is true. And if it is true, how to prove it?
  Let G be a profinite group, rho : G -> GL_n(k) a continuous representation, where k is an
  algebraically closed field with characteristic p. If the character of rho is defined over a
  finite subfield l of k, then since the Brauer group of l is trivial, rho can be defined over l.
  More generally, for any group G, and a representation rho : G -> GL_n(F) over some field F, if
  its character is defined over some subfield K with Br(K) trivial, then rho can also be defined
  over K.

What is stated: the general form (any group G, any field F), with the hypothesis that Br(K) is
trivial replaced by the hypothesis that K is a finite subfield of F. A finite field has trivial
Brauer group (Wedderburn), so this is a special case of the general form, and it contains the
first form for finite groups G (a finite group with the discrete topology is profinite, and
every representation of it is continuous). Mathlib has a Brauer group type
(Mathlib/Algebra/BrauerGroup/Defs.lean) but not the fact that it is trivial for a finite field,
so the finite-field hypothesis is used directly. The post asks about representations; it
assumes neither irreducibility nor semisimplicity anywhere, and none is assumed here.

Conventions:
* A representation of G of degree n over F is a group homomorphism G -> GL_n(F), written
  `G →* GL (Fin n) F`.
* The character of rho is the function x -> trace rho(x); it is defined over K when every
  value trace rho(x) lies in K.
* rho can be defined over K when there is an invertible matrix g over F such that every entry
  of g rho(x) g^-1 lies in K, for every x in G.
* G and F range over types of the lowest universe `Type`.
-/

namespace OMA.S_mo_417354

/-- If the character of a representation `ρ : G →* GL_n(F)` takes all its values in a finite
subfield `K` of `F`, then `ρ` is conjugate over `F` to a representation with all matrix entries
in `K`. -/
theorem main :
    ∀ (G : Type) [Group G] (F : Type) [Field F] (K : Subfield F), Finite K →
      ∀ (n : ℕ) (ρ : G →* GL (Fin n) F),
        (∀ x : G, Matrix.trace (ρ x : Matrix (Fin n) (Fin n) F) ∈ K) →
          ∃ g : GL (Fin n) F, ∀ (x : G) (i j : Fin n),
            ((g * ρ x * g⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j ∈ K := by
  sorry

end OMA.S_mo_417354
