import Mathlib.NumberTheory.NumberField.AdeleRing
import Mathlib.NumberTheory.NumberField.ClassNumber

/-!
# Do the Adeles Split?

Source: https://mathoverflow.net/questions/120585 (Chris Birkbeck, 2013-02-02).

Asks for conditions on a number field `K` under which the short exact sequence of
multiplicative abelian groups
`1 → Kˣ → 𝔸_Kˣ → C_K → 1`
splits, where `Kˣ → 𝔸_Kˣ` is the usual diagonal embedding. Equivalently, the diagonal
embedding `Units.map (algebraMap K (NumberField.AdeleRing (𝓞 K) K)).toMonoidHom` admits a
group-homomorphism retraction `s : (NumberField.AdeleRing (𝓞 K) K)ˣ →* Kˣ`.

We state that the sequence splits for `K = ℚ`, and that splitting for any number field `K`
implies that `(𝓞 K)ˣ` is finite and `NumberField.classNumber K = 1`.
-/

namespace OMA.S_mo_120585

open scoped NumberField

/-- The multiplicative idele exact sequence `1 → Kˣ → 𝔸_Kˣ → C_K → 1` splits as a sequence
of abelian groups, equivalently the diagonal embedding `Kˣ →* 𝔸_Kˣ` admits a retraction. -/
def AdeleSplits (K : Type) [Field K] [NumberField K] : Prop :=
  ∃ s : (NumberField.AdeleRing (𝓞 K) K)ˣ →* Kˣ,
    s.comp (Units.map (algebraMap K (NumberField.AdeleRing (𝓞 K) K)).toMonoidHom) =
      MonoidHom.id Kˣ

/-- The idele exact sequence splits for `K = ℚ`, and for any number field `K` splitting implies
that the unit group `(𝓞 K)ˣ` is finite and `K` has class number `1`. -/
theorem main :
    AdeleSplits ℚ ∧
      ∀ (K : Type) [Field K] [NumberField K],
        AdeleSplits K → Finite (𝓞 K)ˣ ∧ NumberField.classNumber K = 1 := by
  sorry

end OMA.S_mo_120585
