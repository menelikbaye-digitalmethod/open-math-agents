import OMAReductions.R_Green14_W_3_15_R2

/-!
A colouring avoiding both monochromatic progressions must have a red point
in the 15 consecutive positions 102 through 116. Split according to the
first such point. Each search starts with that point marked red and the
earlier positions in the interval marked blue. The reflected-window
witnesses from the parent remain available in every slice.

A Python reproduction of the bitmask search visited 34,345, 40,293, 42,620
and 39,088 nodes in these slices through depth five, counting the seed as
the first red point. These counts measure the beginning of the traversal.
-/

namespace OMA.R_Green14_W_3_15_R2_H2_R1

/-- The first red point in the central interval is 102. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool, c 102 = true →
    (∀ a d : ℕ, 0 < d → a + 2 * d < 218 → ¬ ∀ t ≤ 2, c (a + t * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 14 * d < 218 → ¬ ∀ t ≤ 14, c (a + t * d) = false) →
    (∀ n o : ℕ, n = 201 ∨ n = 206 → o + n ≤ 218 →
      (∃ a d : ℕ, 0 < d ∧ a + 2 * d < n ∧ ∀ t ≤ 2,
        c (o + (a + t * d)) = true ∨ c (o + (n - 1 - (a + t * d))) = true) ∧
      (∃ a d : ℕ, 0 < d ∧ a + 14 * d < n ∧ ∀ t ≤ 14,
        c (o + (a + t * d)) = false ∨ c (o + (n - 1 - (a + t * d))) = false)) →
    False

/-- The first red point in the central interval is between 103 and 104. -/
def H2 : Prop :=
  ∀ (c : ℕ → Bool) (i : ℕ), 103 ≤ i → i ≤ 104 → c i = true →
    (∀ j, 102 ≤ j → j < i → c j = false) →
    (∀ a d : ℕ, 0 < d → a + 2 * d < 218 → ¬ ∀ t ≤ 2, c (a + t * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 14 * d < 218 → ¬ ∀ t ≤ 14, c (a + t * d) = false) →
    (∀ n o : ℕ, n = 201 ∨ n = 206 → o + n ≤ 218 →
      (∃ a d : ℕ, 0 < d ∧ a + 2 * d < n ∧ ∀ t ≤ 2,
        c (o + (a + t * d)) = true ∨ c (o + (n - 1 - (a + t * d))) = true) ∧
      (∃ a d : ℕ, 0 < d ∧ a + 14 * d < n ∧ ∀ t ≤ 14,
        c (o + (a + t * d)) = false ∨ c (o + (n - 1 - (a + t * d))) = false)) →
    False

/-- The first red point in the central interval is between 105 and 107. -/
def H3 : Prop :=
  ∀ (c : ℕ → Bool) (i : ℕ), 105 ≤ i → i ≤ 107 → c i = true →
    (∀ j, 102 ≤ j → j < i → c j = false) →
    (∀ a d : ℕ, 0 < d → a + 2 * d < 218 → ¬ ∀ t ≤ 2, c (a + t * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 14 * d < 218 → ¬ ∀ t ≤ 14, c (a + t * d) = false) →
    (∀ n o : ℕ, n = 201 ∨ n = 206 → o + n ≤ 218 →
      (∃ a d : ℕ, 0 < d ∧ a + 2 * d < n ∧ ∀ t ≤ 2,
        c (o + (a + t * d)) = true ∨ c (o + (n - 1 - (a + t * d))) = true) ∧
      (∃ a d : ℕ, 0 < d ∧ a + 14 * d < n ∧ ∀ t ≤ 14,
        c (o + (a + t * d)) = false ∨ c (o + (n - 1 - (a + t * d))) = false)) →
    False

/-- The first red point in the central interval is between 108 and 116. -/
def H4 : Prop :=
  ∀ (c : ℕ → Bool) (i : ℕ), 108 ≤ i → i ≤ 116 → c i = true →
    (∀ j, 102 ≤ j → j < i → c j = false) →
    (∀ a d : ℕ, 0 < d → a + 2 * d < 218 → ¬ ∀ t ≤ 2, c (a + t * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 14 * d < 218 → ¬ ∀ t ≤ 14, c (a + t * d) = false) →
    (∀ n o : ℕ, n = 201 ∨ n = 206 → o + n ≤ 218 →
      (∃ a d : ℕ, 0 < d ∧ a + 2 * d < n ∧ ∀ t ≤ 2,
        c (o + (a + t * d)) = true ∨ c (o + (n - 1 - (a + t * d))) = true) ∧
      (∃ a d : ℕ, 0 < d ∧ a + 14 * d < n ∧ ∀ t ≤ 14,
        c (o + (a + t * d)) = false ∨ c (o + (n - 1 - (a + t * d))) = false)) →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_15_R2.H2 := by
  classical
  intro h1 h2 h3 h4 c windows
  by_contra noProgression
  have noRed (a d : ℕ) (hd : 0 < d) (ha : a + 2 * d < 218) :
      ¬ ∀ t ≤ 2, c (a + t * d) = true := by
    intro hr
    exact noProgression ⟨true, a, d, hd, ha, hr⟩
  have noBlue (a d : ℕ) (hd : 0 < d) (ha : a + 14 * d < 218) :
      ¬ ∀ t ≤ 14, c (a + t * d) = false := by
    intro hb
    exact noProgression ⟨false, a, d, hd, ha, hb⟩
  have central : ∃ i : ℕ, 102 ≤ i ∧ i ≤ 116 ∧ c i = true := by
    by_contra missing
    apply noBlue 102 1 (by decide) (by decide)
    intro t ht
    rw [Nat.mul_one]
    cases hc : c (102 + t) with
    | false => rfl
    | true => exact False.elim (missing ⟨102 + t, by omega, by omega, hc⟩)
  let i := Nat.find central
  have hi : 102 ≤ i ∧ i ≤ 116 ∧ c i = true := Nat.find_spec central
  have earlier (j : ℕ) (hj : 102 ≤ j) (hji : j < i) : c j = false := by
    cases hc : c j with
    | false => rfl
    | true => exact False.elim (Nat.find_min central hji ⟨hj, by omega, hc⟩)
  by_cases hFirst : i ≤ 102
  · have hIndex : i = 102 := by omega
    exact h1 c (hIndex ▸ hi.2.2) noRed noBlue windows
  by_cases hSecond : i ≤ 104
  · exact h2 c i (by omega) hSecond hi.2.2 earlier noRed noBlue windows
  by_cases hThird : i ≤ 107
  · exact h3 c i (by omega) hThird hi.2.2 earlier noRed noBlue windows
  exact h4 c i (by omega) hi.2.1 hi.2.2 earlier noRed noBlue windows

end OMA.R_Green14_W_3_15_R2_H2_R1
