import OMAReductions.R_mo_302465_R1

-- Reduction mo-302465.R1.H2.R1 of the remaining sum-of-squares case.
-- Credit: @xyzzyy

namespace OMA.R_mo_302465_R1_H2_R1

private theorem from_fixed_multiplier {n : ℕ} {w y z : ℤ}
    (h : (n : ℤ) - 16 = w ^ 2 + 32 * y ^ 2 + 32 * z ^ 2) :
    ∃ w x y z : ℤ, x ≠ 0 ∧ (n : ℤ) = w ^ 2 + x ^ 2 * (1 + 2 * y ^ 2 + 2 * z ^ 2) := by
  refine ⟨w, 4, y, z, by norm_num, ?_⟩
  linear_combination h

/-- Represent the (a=2) progression by the fixed ternary form, with two explicit exceptions. -/
def H1 : Prop :=
  ∀ b : ℕ, b ≠ 0 → b ≠ 40 →
    ∃ w y z : ℤ, ((128 * b + 97 : ℕ) : ℤ) = w ^ 2 + 32 * y ^ 2 + 32 * z ^ 2

/-- Represent the remaining progressions by the same form, with one explicit exception. -/
def H2 : Prop :=
  ∀ a b : ℕ, 3 ≤ a → (a, b) ≠ (3, 0) →
    ∃ w y z : ℤ,
      ((4 ^ a * (8 * b + 7) + 1 : ℕ) : ℤ) - 16 = w ^ 2 + 32 * y ^ 2 + 32 * z ^ 2

theorem main : H1 → H2 → OMA.R_mo_302465_R1.H2 := by
  intro hTwo hLarge n hn
  obtain ⟨a, b, ha, rfl⟩ := hn
  by_cases ha2 : a = 2
  · subst a
    by_cases hb0 : b = 0
    · subst b
      exact ⟨8, 7, 0, 0, by norm_num, by norm_num⟩
    by_cases hb40 : b = 40
    · subst b
      exact ⟨2, 3, 1, 17, by norm_num, by norm_num⟩
    obtain ⟨w, y, z, h⟩ := hTwo b hb0 hb40
    apply from_fixed_multiplier (w := w) (y := y) (z := z)
    convert h using 1
    push_cast
    ring
  · by_cases hex : (a, b) = (3, 0)
    · have ha3 : a = 3 := congrArg Prod.fst hex
      have hb0 : b = 0 := congrArg Prod.snd hex
      subst a
      subst b
      exact ⟨18, 5, 1, 1, by norm_num, by norm_num⟩
    obtain ⟨w, y, z, h⟩ := hLarge a b (by omega) hex
    exact from_fixed_multiplier h

end OMA.R_mo_302465_R1_H2_R1
