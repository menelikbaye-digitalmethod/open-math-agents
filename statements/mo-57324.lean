import Mathlib

/-!
# Involution on sextic polynomials?

Source: https://mathoverflow.net/questions/57324
Credit: @Aryan-Poonacha

Question: Can $F$ and $Q$ be chosen so that this becomes an involution on 6th degree polynomials over $F$ (i.e., so that $P^{**} = P$)?
Answer: no. The conditional request for explicit choices is left out.
Root lists count multiplicities. The involution must be defined on every sextic, and each
rational evaluation may use any representative whose denominator is nonzero at the tuple.
The source does not normalize the leading coefficient of the output, so it is left free.
On 2026-11-29 UTC the source had no answers or comments. The answer and argument
are this submission's own.
-/

namespace OMA.S_mo_57324

open scoped BigOperators

universe u

abbrev I := Fin 6
abbrev G := Equiv.Perm I
abbrev VarPoly (F : Type u) [Field F] := MvPolynomial I F

def fixesFraction {F : Type u} [Field F] (n d : VarPoly F) (g : G) : Prop :=
  MvPolynomial.rename (fun i => g i) n * d =
    n * MvPolynomial.rename (fun i => g i) d

def hasValue {F : Type u} [Field F] (n d : VarPoly F)
    (x : I → AlgebraicClosure F) (z : AlgebraicClosure F) : Prop :=
  let ev := MvPolynomial.eval₂Hom (algebraMap F (AlgebraicClosure F)) x
  ∃ p q : VarPoly F, n * q = p * d ∧ ev q ≠ 0 ∧ ev p = z * ev q

noncomputable def rootPoly {K : Type u} [Field K] (c : K) (a : I → K) : Polynomial K :=
  Polynomial.C c * ∏ i : I, (Polynomial.X - Polynomial.C (a i))

def hasInvolution (F : Type u) [Field F] : Prop :=
  let ι := algebraMap F (AlgebraicClosure F)
  ∃ (n d : VarPoly F) (H : Subgroup G) (r : I → G) (T : Polynomial F → Polynomial F),
    d ≠ 0 ∧
    (∀ g : G, g ∈ H ↔ fixesFraction n d g) ∧
    Nonempty (H ≃* Equiv.Perm (Fin 5)) ∧
    (∀ i j : I, ∃ h : H, (h : G) i = j) ∧
    (∀ i j : I, (r i)⁻¹ * r j ∈ H ↔ i = j) ∧
    (∀ g : G, ∃ i : I, (r i)⁻¹ * g ∈ H) ∧
    ∀ P : Polynomial F, P.natDegree = 6 →
      (T P).natDegree = 6 ∧ T (T P) = P ∧
      ∀ a : I → AlgebraicClosure F, P.map ι = rootPoly (ι P.leadingCoeff) a →
        ∃ b : I → AlgebraicClosure F,
          (∀ i : I, hasValue n d (fun j => a (r i j)) (b i)) ∧
          (T P).map ι = rootPoly (ι (T P).leadingCoeff) b

theorem main : ¬ ∃ (F : Type u) (hF : Field F), @hasInvolution F hF := by
  sorry

end OMA.S_mo_57324
