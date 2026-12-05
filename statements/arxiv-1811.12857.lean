import Mathlib

/-!
# MacMahon factorization for coloured plane partitions

Source: https://arxiv.org/html/1811.12857
Credit: @romechenko

Conjecture 3.1 of Davison, Ongaro, and Szendrői. We use the finite
character group H of the diagonal group G. The three coordinate
characters generate H by faithfulness and sum to zero by determinant
one. Conversely such a triple gives a faithful diagonal action of the
dual of H in SL₃. The MacMahon series is defined by its ordinary plane
partition coefficients. Substitution of the product of the variables
puts its degree-k coefficient at the exponent vector constant at k.
-/

namespace OMA.S_arxiv_1811_12857

abbrev Box := ℕ × ℕ × ℕ

def IsPlanePartition (P : Finset Box) : Prop :=
  IsLowerSet (P : Set Box)

def boxColour {H : Type} [AddCommGroup H] (a b c : H) (p : Box) : H :=
  p.1 • a + p.2.1 • b + p.2.2 • c

noncomputable def colouredSeries {H : Type} [AddCommGroup H] (a b c : H) :
    MvPowerSeries H ℕ := by
  classical
  exact (fun d : H →₀ ℕ =>
    Set.ncard {P : Finset Box | IsPlanePartition P ∧
      ∀ h, (P.filter fun p => boxColour a b c p = h).card = d h})

noncomputable def macMahonAtProduct (H : Type) [Zero H] : MvPowerSeries H ℕ := by
  classical
  exact (fun d : H →₀ ℕ =>
    if ∀ h, d h = d 0 then
      Set.ncard {P : Finset Box | IsPlanePartition P ∧ P.card = d 0}
    else 0)

theorem main :
    ∀ (H : Type) [AddCommGroup H] [Fintype H] (a b c : H),
      a + b + c = 0 → AddSubgroup.closure ({a, b, c} : Set H) = ⊤ →
      ∃ reduced : MvPowerSeries H ℕ,
        colouredSeries a b c = macMahonAtProduct H ^ Fintype.card H * reduced := by
  sorry

end OMA.S_arxiv_1811_12857
