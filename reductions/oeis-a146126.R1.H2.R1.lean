import OMAReductions.R_oeis_a146126_R1

/-!
# Compute the nine-window board counts by marking one occupied component

The counting method is adapted from @Mapika's nine-window argument (PR 53393)
for the sequence of R. H. Hardin, with conjectures of Václav Kotěšovec and Colin
Barker, registered by @VashaTS. The marked-family proof of the recurrence and
independent numerical implementation are by @loredan1994.

H1 connects the literal board count to a finite coefficient recurrence. The
correction for an incompatible pair works because a connected triple of
placements, including repeated placements, exceeds at least one window's
capacity. The component bijection and coefficient recurrence are verified on
the research fork. H2 asks for independent certification of the arithmetic evaluations.
-/

open Finset
open scoped Classical
open private SquareWindows.window SquareWindows.cutConnected SquareWindows.goodNeighbours
  SquareWindows.linked from OMAReductions.R_oeis_a146126_R1

namespace OMA.R_oeis_a146126_R1_H2_R1

/-- The normalized recurrence counts the source arrays. -/
def H1 : Prop := ∀ n : ℕ, 13 ≤ n → n ≤ 18 →
  let Cell := Fin n × Fin n
  let Axis := Fin 3 × Fin 3
  let T : Axis →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ => 5
  let U := (Finset.univ : Finset (Finset Cell)).filter fun a =>
    SquareWindows.cutConnected a ∧ a.card ≤ 5 ∧ SquareWindows.goodNeighbours a
  let w (a : Finset Cell) : Axis →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i =>
    (a ∩ SquareWindows.window n i.1 i.2).card
  let hit (a b : Finset Cell) : Prop := ∃ p ∈ a, ∃ q ∈ b, SquareWindows.linked p q
  ∃ v : (Axis →₀ ℕ) → ℕ, OMA.S_oeis_a146126.a n = v T ∧ v 0 = 1 ∧
    (∀ s : Axis →₀ ℕ, s ≤ T → ∀ i : Axis,
      let residual (d : Axis →₀ ℕ) := if d ≤ s then v (s-d) else 0
      s i * v s + (∑ a ∈ U, w a i * ∑ b ∈ U.filter (hit a), residual (w a+w b)) =
        ∑ a ∈ U, w a i * residual (w a))

/-- Evaluate the finite recurrence on the six boards, with any correct choice of pivots. -/
def H2 : Prop := ∀ n : ℕ, 13 ≤ n → n ≤ 18 →
  let Cell := Fin n × Fin n
  let Axis := Fin 3 × Fin 3
  let T : Axis →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ => 5
  let U := (Finset.univ : Finset (Finset Cell)).filter fun a =>
    SquareWindows.cutConnected a ∧ a.card ≤ 5 ∧ SquareWindows.goodNeighbours a
  let w (a : Finset Cell) : Axis →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i =>
    (a ∩ SquareWindows.window n i.1 i.2).card
  let hit (a b : Finset Cell) : Prop := ∃ p ∈ a, ∃ q ∈ b, SquareWindows.linked p q
  ∀ v : (Axis →₀ ℕ) → ℕ, v 0 = 1 →
    (∀ s : Axis →₀ ℕ, s ≤ T → ∀ i : Axis,
      let residual (d : Axis →₀ ℕ) := if d ≤ s then v (s-d) else 0
      s i * v s + (∑ a ∈ U, w a i * ∑ b ∈ U.filter (hit a), residual (w a+w b)) =
        ∑ a ∈ U, w a i * residual (w a)) →
    v T = ([2829619,4281852,6235203,8794216,12073419,16197324] : List ℕ).getD (n-13) 0

theorem main : H1 → H2 → OMA.R_oeis_a146126_R1.H2 := by
  intro geo arithmetic n lo hi
  obtain ⟨v, source, initial, recurrence⟩ := geo n lo hi
  exact source.trans (arithmetic n lo hi v initial recurrence)

end OMA.R_oeis_a146126_R1_H2_R1
