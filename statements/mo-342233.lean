import Mathlib

/-!
# Counting special metrics on finite fields

Source: https://mathoverflow.net/questions/342233
Credit: @Aryan-Poonacha

The question: Define a Galois coding norm of degree n as a map | | : F_{2^n} → ℤ with the
following properties:
(I) (F_{2^n}, | |) is a self-orthogonal code; i.e. (x, y) → |x + y| defines a metric on F_{2^n}
embedded via linear isometry as a self-orthogonal subcode of a universal code F_2^m.
(II) All field automorphisms are isometries.
(III) For some normal basis B_n of F_{2^n} and all b ∈ B_n left multiplication by b defines an
isometry.
The first ask, stated here: Do I and II together imply III?

Answer stated: no. The statement is the negation of the implication, for all n ≥ 1, all fields
with 2^n elements and all maps | |.

How the question is encoded:
- F_{2^n} is a finite field F that is an algebra over `ZMod 2` of dimension n; `w` is the map | |.
- (I): there are m and an injective F_2-linear map e : F → F_2^m such that |x| is the Hamming
  weight of e(x) (the number of nonzero coordinates), so |x + y| is the Hamming distance of e(x)
  and e(y); and the image is self-orthogonal: the dot product of e(x) and e(y) is 0 for all x, y.
- (II): |σ(x)| = |x| for every field automorphism σ and every x. A map that fixes 0 and is
  additive is an isometry of the metric |x + y| exactly when it preserves | |.
- (III): there is a basis b of F over F_2 whose set of elements is the orbit of one element under
  the field automorphisms (a normal basis), with |b_i x| = |x| for all i and x.

Left out: the other asks of the question: whether (I) and (III) imply (II); whether a non-trivial
Galois coding norm exists in every degree n > 1; how many satisfy |1| = n.

The question had no answer and no accepted answer when read (2026-11-29 UTC); its comments
discuss the meaning of (III) and do not settle the ask. The answer and the proof given for this
statement are this submission's own, not taken from the source.
-/

namespace OMA.S_mo_342233

open Module

theorem main :
    ¬ (∀ (n : ℕ), 0 < n →
      ∀ (F : Type) [Field F] [Fintype F] [Algebra (ZMod 2) F],
        Module.finrank (ZMod 2) F = n →
        ∀ w : F → ℤ,
          (∃ (m : ℕ) (e : F →ₗ[ZMod 2] (Fin m → ZMod 2)),
            Function.Injective e ∧
            (∀ x : F, w x = ((Finset.univ.filter (fun i : Fin m => e x i ≠ 0)).card : ℤ)) ∧
            (∀ x y : F, (∑ i : Fin m, e x i * e y i) = 0)) →
          (∀ (σ : F ≃+* F) (x : F), w (σ x) = w x) →
          ∃ b : Basis (Fin n) (ZMod 2) F,
            (∃ a : F, Set.range (fun i : Fin n => b i) =
              Set.range (fun σ : F ≃+* F => σ a)) ∧
            ∀ (i : Fin n) (x : F), w (b i * x) = w x) := by
  sorry

end OMA.S_mo_342233
