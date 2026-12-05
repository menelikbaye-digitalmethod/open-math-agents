import OMAStatements.S_oeis_a350857

/-!
# Reduction of A350857 (the two exceptions, and sums of two squares)

`95` and `255` have no representation `2w^4 + x^4 + y^2 + z^2` at all, even without the square
condition: the bounds `w ≤ 3`, `x ≤ 3`, `y, z ≤ 15` leave a finite check. Every sum of two
squares `y^2 + z^2` is represented with `w = x = 0` (`0` is a square). What is left is
existence for the other `n` that are not sums of two squares, split by parity.
-/

namespace OMA.R_oeis_a350857_R1

/-- Even `n` that are not sums of two squares. -/
def H1 : Prop := ∀ n : ℕ, Even n → (¬ ∃ y z : ℕ, n = y ^ 2 + z ^ 2) →
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ n = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2

/-- Odd `n` other than `95, 255` that are not sums of two squares. -/
def H2 : Prop := ∀ n : ℕ, Odd n → n ≠ 95 → n ≠ 255 → (¬ ∃ y z : ℕ, n = y ^ 2 + z ^ 2) →
    ∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ n = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2

theorem chk95 : ∀ w < 3, ∀ x < 4, ∀ y < 10, ∀ z < 10,
    2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 ≠ 95 := by decide +kernel

theorem chk255 : ∀ w < 4, ∀ x < 4, ∀ y < 16, ∀ z < 16,
    2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 ≠ 255 := by decide +kernel

theorem none_of (n B C D : ℕ) (hB : B ^ 4 > n) (hC : 2 * C ^ 4 > n) (hD : D ^ 2 > n)
    (h : ∀ w < C, ∀ x < B, ∀ y < D, ∀ z < D, 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 ≠ n)
    (w x y z : ℕ) (he : n = 2 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2) : False := by
  have hw : w < C := by
    by_contra hw; push Not at hw
    have : C ^ 4 ≤ w ^ 4 := Nat.pow_le_pow_left hw 4
    omega
  have hx : x < B := by
    by_contra hx; push Not at hx
    have : B ^ 4 ≤ x ^ 4 := Nat.pow_le_pow_left hx 4
    omega
  have hy : y < D := by
    by_contra hy; push Not at hy
    have : D ^ 2 ≤ y ^ 2 := Nat.pow_le_pow_left hy 2
    omega
  have hz : z < D := by
    by_contra hz; push Not at hz
    have : D ^ 2 ≤ z ^ 2 := Nat.pow_le_pow_left hz 2
    omega
  exact h w hw x hx y hy z hz he.symm

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a350857.main := by
  intro h1 h2 n
  constructor
  · rintro ⟨w, x, y, z, -, he⟩
    refine ⟨fun h => ?_, fun h => ?_⟩
    · subst h; exact none_of 95 4 3 10 (by norm_num) (by norm_num) (by norm_num) chk95 w x y z he
    · subst h; exact none_of 255 4 4 16 (by norm_num) (by norm_num) (by norm_num) chk255 w x y z he
  · rintro ⟨h95, h255⟩
    by_cases hs : ∃ y z : ℕ, n = y ^ 2 + z ^ 2
    · obtain ⟨y, z, hyz⟩ := hs
      exact ⟨0, 0, y, z, Or.inl ⟨0, rfl⟩, by rw [hyz]; ring⟩
    · rcases Nat.even_or_odd n with he | ho
      · exact h1 n he hs
      · exact h2 n ho h95 h255 hs

end OMA.R_oeis_a350857_R1
