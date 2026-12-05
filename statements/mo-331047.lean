import Mathlib

/-!
# Is a Maximal Cohen-Macaulay sheaf on a Cohen-Macaulay scheme locally free?

Source: https://mathoverflow.net/questions/331047
Credit: @xor2k

The question (MathOverflow 331047) reads:
  Let F be a Maximal Cohen-Macaulay module on a Cohen-Macaulay scheme X.
  By definition depth_{O_{X,x}}(F_x) = dim(O_{X,x}) and depth(O_{X,x}) = dim(O_{X,x}).
  Now the Auslander-Buchsbaum formula implies that F_x is projective. This result seems
  somewhat surprising to me. Can someone enlighten me?

What is stated: the claim of the post, at the level of the stalks, in the form of the
title: for every Noetherian Cohen-Macaulay local ring R and every maximal Cohen-Macaulay
R-module M, the module M is projective. Being locally free is a statement about the stalks
F_x, which are maximal Cohen-Macaulay modules over the Cohen-Macaulay local rings O_{X,x};
conversely every Cohen-Macaulay local ring R is the stalk of the Cohen-Macaulay scheme
Spec R at its closed point, and every finitely generated module over it is a coherent sheaf
there. The request to be enlightened is not a mathematical claim and is not stated.

Conventions (standard definitions, written out because Mathlib has no notion of depth):
* `depth R M` is the supremum, in the extended naturals, of the lengths of the M-regular
  sequences (Mathlib `RingTheory.Sequence.IsRegular`: each element is a nonzerodivisor on
  the quotient by the previous ones, and M / (r_1, ..., r_n) M is nonzero) whose entries lie
  in the maximal ideal of R.
* A maximal Cohen-Macaulay module is a nonzero finitely generated module M with
  depth M = dim R (Krull dimension `ringKrullDim R`).
* A Cohen-Macaulay local ring is a Noetherian local ring that is a maximal Cohen-Macaulay
  module over itself.
* Projective is Mathlib `Module.Projective` (for finitely generated modules over a local
  ring this is the same as free, that is locally free for the sheaf).
-/

namespace OMA.S_mo_331047

/-- The depth of `M` over the local ring `R`: the supremum of the lengths of the
`M`-regular sequences with entries in the maximal ideal. -/
noncomputable def depth (R : Type) [CommRing R] [IsLocalRing R] (M : Type) [AddCommGroup M]
    [Module R M] : ℕ∞ :=
  ⨆ (rs : List R) (_ : RingTheory.Sequence.IsRegular M rs ∧
    ∀ r ∈ rs, r ∈ IsLocalRing.maximalIdeal R), (rs.length : ℕ∞)

/-- A maximal Cohen-Macaulay module: nonzero, finitely generated, depth equal to the
Krull dimension of the ring. -/
def IsMaximalCohenMacaulay (R : Type) [CommRing R] [IsLocalRing R] (M : Type)
    [AddCommGroup M] [Module R M] : Prop :=
  Nontrivial M ∧ Module.Finite R M ∧ ((depth R M : ℕ∞) : WithBot ℕ∞) = ringKrullDim R

/-- A Noetherian local ring is Cohen-Macaulay if it is a maximal Cohen-Macaulay module
over itself. -/
def IsCohenMacaulayLocalRing (R : Type) [CommRing R] [IsLocalRing R] : Prop :=
  IsNoetherianRing R ∧ IsMaximalCohenMacaulay R R

/-- The claim of the post: every maximal Cohen-Macaulay module over a Cohen-Macaulay local
ring is projective (so a maximal Cohen-Macaulay sheaf on a Cohen-Macaulay scheme would be
locally free). -/
theorem main :
    ∀ (R : Type) [CommRing R] [IsLocalRing R], IsCohenMacaulayLocalRing R →
      ∀ (M : Type) [AddCommGroup M] [Module R M], IsMaximalCohenMacaulay R M →
        Module.Projective R M := by
  sorry

end OMA.S_mo_331047
