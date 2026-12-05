import OMAReductions.R_OeisA228425_conjecture_5_R1

open OeisA228425

namespace OMA.R_OeisA228425_conjecture_5_R1_H2_R2

def H1 : Prop := ∀ sides other : ℕ, 4 ≤ sides → (sides, other) ∈ sunPolygonalPairs →
  ∀ total : ℕ, 1 < total →
    (∃ left right : ℕ, 0 < left ∧ 0 < right ∧ left + right = total ∧
      Nat.Prime (Nat.polygonalNumber sides left + Nat.polygonalNumber other right)) ∨
    ∃ left right small large : ℕ, 0 < left ∧ 0 < right ∧ left + right = total ∧
      small.Prime ∧ large.Prime ∧ small ≤ large ∧
      Nat.polygonalNumber sides left + Nat.polygonalNumber other right = small * large

def H2 : Prop := ∀ sides other : ℕ, 4 ≤ sides → (sides, other) ∈ sunPolygonalPairs →
  ∀ left right factor : ℕ, 0 < left → 0 < right → factor.Prime →
    Nat.polygonalNumber sides left + Nat.polygonalNumber other right = factor ^ 2 →
    ∃ newLeft newRight : ℕ, 0 < newLeft ∧ 0 < newRight ∧ newLeft + newRight = left + right ∧
      Nat.Prime (Nat.polygonalNumber sides newLeft + Nat.polygonalNumber other newRight)

def H3 : Prop := ∀ sides other : ℕ, 4 ≤ sides → (sides, other) ∈ sunPolygonalPairs →
  ∀ left right small large : ℕ, 0 < left → 0 < right → small.Prime → large.Prime → small < large →
    Nat.polygonalNumber sides left + Nat.polygonalNumber other right = small * large →
    (∃ newLeft newRight : ℕ, 0 < newLeft ∧ 0 < newRight ∧ newLeft + newRight = left + right ∧
      Nat.Prime (Nat.polygonalNumber sides newLeft + Nat.polygonalNumber other newRight)) ∨
    ∃ newLeft newRight nextSmall nextLarge : ℕ, 0 < newLeft ∧ 0 < newRight ∧
      newLeft + newRight = left + right ∧ nextSmall.Prime ∧ nextLarge.Prime ∧ nextSmall ≤ nextLarge ∧
      nextLarge - nextSmall < large - small ∧
      Nat.polygonalNumber sides newLeft + Nat.polygonalNumber other newRight = nextSmall * nextLarge

theorem main : H1 → H2 → H3 → OMA.R_OeisA228425_conjecture_5_R1.H2 := by
  classical
  intro seed squares descend sides other sidesBound listed total totalBound
  rcases seed sides other sidesBound listed total totalBound with found | composite
  · exact found
  · let gapWitness (gap : ℕ) : Prop := ∃ left right small large : ℕ,
      0 < left ∧ 0 < right ∧ left + right = total ∧ small.Prime ∧ large.Prime ∧ small ≤ large ∧
      large - small = gap ∧ Nat.polygonalNumber sides left + Nat.polygonalNumber other right = small * large
    have hasGap : ∃ gap, gapWitness gap := by
      obtain ⟨left, right, small, large, leftPos, rightPos, split, smallPrime, largePrime, ordered, value⟩ := composite
      exact ⟨large - small, left, right, small, large, leftPos, rightPos, split,
        smallPrime, largePrime, ordered, rfl, value⟩
    obtain ⟨left, right, small, large, leftPos, rightPos, split, smallPrime, largePrime, ordered, gapEq, value⟩ :=
      (Nat.find_spec hasGap : gapWitness (Nat.find hasGap))
    rcases eq_or_lt_of_le ordered with equal | different
    · have square : Nat.polygonalNumber sides left + Nat.polygonalNumber other right = small ^ 2 := by
        simpa only [← equal, pow_two] using value
      simpa only [split] using squares sides other sidesBound listed left right small leftPos rightPos smallPrime square
    · rcases descend sides other sidesBound listed left right small large leftPos rightPos smallPrime largePrime different value with found | improved
      · simpa only [split] using found
      · obtain ⟨newLeft, newRight, nextSmall, nextLarge, newLeftPos, newRightPos, newSplit, nextSmallPrime,
          nextLargePrime, nextOrdered, decreases, newValue⟩ := improved
        have better : gapWitness (nextLarge - nextSmall) :=
          ⟨newLeft, newRight, nextSmall, nextLarge, newLeftPos, newRightPos, newSplit.trans split,
            nextSmallPrime, nextLargePrime, nextOrdered, rfl, newValue⟩
        exact (Nat.find_min hasGap (by simpa only [gapEq] using decreases) better).elim

end OMA.R_OeisA228425_conjecture_5_R1_H2_R2
