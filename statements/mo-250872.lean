import Mathlib

/-!
# MathOverflow 250872

Source: https://mathoverflow.net/questions/250872

Let `R` be a Cohen–Macaulay ring and `P` a prime ideal. Is the sequence
`depth(R / P^{(n)})` of depths of the successive symbolic powers eventually
constant?

Mathlib does not yet package depth or symbolic powers, so both are defined
here in the usual way. Depth of a module is the supremum of the lengths of
regular sequences on that module. The `n`th symbolic power of a prime `P` is
the contraction of `P^n` extended to the localization at `P`. A Noetherian
ring is Cohen–Macaulay when, at every maximal ideal, the depth of the
localization equals its Krull dimension.
-/

open Ideal

/-- Depth of an `R`-module: the supremum of the lengths of regular sequences. -/
noncomputable def Module.depth (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] : ℕ∞ :=
  sSup { (rs.length : ℕ∞) | (rs : List R) (_ : RingTheory.Sequence.IsRegular M rs) }

/-- The `n`th symbolic power of a prime ideal `P`. -/
noncomputable def Ideal.symbolicPower {R : Type*} [CommRing R] (P : Ideal R) [P.IsPrime] (n : ℕ) :
    Ideal R :=
  (P ^ n).map (algebraMap R (Localization.AtPrime P)) |>.comap (algebraMap R (Localization.AtPrime P))

/-- A Noetherian ring is Cohen–Macaulay if at every maximal ideal the depth of
the localization equals its Krull dimension. -/
def IsCohenMacaulayRing (R : Type*) [CommRing R] : Prop :=
  ∀ (P : Ideal R) [P.IsMaximal],
    ringKrullDim (Localization.AtPrime P) = Module.depth (Localization.AtPrime P) (Localization.AtPrime P)

namespace OMA.S_mo_250872

theorem main :
    ∀ (R : Type) [CommRing R] [IsNoetherianRing R],
      IsCohenMacaulayRing R →
        ∀ (P : Ideal R) [P.IsPrime],
          ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
            Module.depth R (R ⧸ P.symbolicPower n) =
              Module.depth R (R ⧸ P.symbolicPower N) := by
  sorry

end OMA.S_mo_250872
