import Mathlib

/-!
Source: https://mathoverflow.net/questions/219743
Credit: @joaonevess

> Claim: Let $a_1,...,a_n \in k^*$ be such that $\prod_i a_i = -1$.
> Then $[a_1] \cup [a_2] \cup ... \cup [a_n] = 0$.
>
> Is this claim true?

The characteristic assumption is that two is nonzero in the field k.
The entries are units, and Fin (n + 1) indexes a list of any positive
length. The field L is an algebraic closure of k. Its k-automorphisms
have Mathlib's Krull topology. For each entry, a square root r in L
gives the Kummer character, valued in ZMod 2, of whether the automorphism
fixes or negates r. The two choices of root give the same character.
Quantifying over roots thus expresses the same claim as choosing them.

The cup product is represented by the homogeneous continuous cochain
that multiplies the successive characters on g_i⁻¹ * g_{i+1}.
Its class vanishes exactly when that cochain is the coboundary of a
locally constant cochain invariant under simultaneous left translation.
The homogeneous coboundary deletes one vertex at a time and sums the
results, since signs agree in ZMod 2. These are continuous group cochains
with discrete trivial coefficients, as in Galois cohomology.

The cached answer by the asker confirms the original claim is false and
then discusses a different coefficient group. The disproof here uses
three entries equal to minus one over the reals. Evaluations on tuples
of identity and complex conjugation rule out a coboundary.
No numerical source data are given.
-/

namespace OMA.S_mo_219743

open scoped BigOperators

noncomputable def sign {k L : Type} [Field k] [Field L] [Algebra k L]
    (r : L) (g : L ≃ₐ[k] L) : ZMod 2 := by
  classical
  exact if g r = r then 0 else 1

noncomputable def cup {k L : Type} [Field k] [Field L] [Algebra k L] {n : ℕ}
    (r : Fin (n + 1) → L) (g : Fin (n + 2) → (L ≃ₐ[k] L)) : ZMod 2 :=
  ∏ i, sign (r i) ((g i.castSucc)⁻¹ * g i.succ)

def coboundary {G : Type} {n : ℕ}
    (f : (Fin (n + 1) → G) → ZMod 2) (g : Fin (n + 2) → G) : ZMod 2 :=
  ∑ i : Fin (n + 2), f (g ∘ i.succAbove)

def CupVanishes {k L : Type} [Field k] [Field L] [Algebra k L] {n : ℕ}
    (r : Fin (n + 1) → L) : Prop :=
  ∃ f : (Fin (n + 1) → (L ≃ₐ[k] L)) → ZMod 2,
    IsLocallyConstant f ∧
    (∀ h g, f (fun i => h * g i) = f g) ∧
    (∀ g, coboundary f g = cup r g)

theorem main :
    ∀ (k : Type) [Field k], (2 : k) ≠ 0 →
      ∀ (L : Type) [Field L] [Algebra k L] [IsAlgClosure k L]
        (n : ℕ) (a : Fin (n + 1) → kˣ),
        (∏ i, (a i : k)) = -1 →
        ∀ r : Fin (n + 1) → L,
          (∀ i, (r i)^2 = algebraMap k L (a i : k)) →
          CupVanishes (k := k) r := by
  sorry

end OMA.S_mo_219743
