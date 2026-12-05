import Mathlib.GroupTheory.PushoutI
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Data.Complex.Basic

namespace OMA.S_arxiv_2104_01251

abbrev SL2 := Matrix.SpecialLinearGroup (Fin 2) ℂ

def peripheralEigenpair (longitude meridian : SL2) (L M : ℂ) : Prop :=
  longitude.1 1 0 = 0 ∧ meridian.1 1 0 = 0 ∧
  longitude.1 0 0 = L ∧ meridian.1 0 0 = M

/-- Schilder, Lemma 4.1, in a common upper-triangular peripheral basis.
The connecting annulus supplies the amalgamating cyclic group C with meridian μ.
The longitude of the connected sum is the product of the two longitudes. -/
theorem main : ∀ {C : Type*} [Group C] (μ : C) (hμ : ∀ c : C, ∃ k : ℤ, μ ^ k = c)
    {G : Bool → Type*} [∀ i, Group (G i)] (a : ∀ i, C →* G i)
    (longitude : ∀ i, G i) (ρ : ∀ i, G i →* SL2) (L : Bool → ℂ) (M : ℂ)
    (h : ∀ i, peripheralEigenpair (ρ i (longitude i)) (ρ i (a i μ)) (L i) M),
    (∃ R : Monoid.PushoutI a →* SL2, (∀ i, R.comp (Monoid.PushoutI.of i) = ρ i) ∧
      peripheralEigenpair
        (R (Monoid.PushoutI.of false (longitude false) * Monoid.PushoutI.of true (longitude true)))
        (R (Monoid.PushoutI.base a μ)) (L false * L true) M) ↔
      ρ false (a false μ) = ρ true (a true μ) := by
  sorry

end OMA.S_arxiv_2104_01251
