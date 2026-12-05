import OMAStatements.S_oeis_a281659

/-!
# Reduction of A281659 (the exceptions `71, 85`, and squares)

The set of representations of `n` is finite (every coordinate is at most `n`), so `0 < a n`
is the existence of one representation. For `n = 71` and `n = 85` a finite check over
`x, y, z, w < 10` shows that no `x^2 + y^2 + z^2 + w^2 = n` makes
`9x^2 + 16y^2 + 24z^2 + 48w^2` a square. A square `n = x^2` is represented by `(x, 0, 0, 0)`.
What is left is existence for the other non-square `n`, split by parity.
-/

namespace OMA.R_oeis_a281659_R1

open OMA.S_oeis_a281659

/-- Even non-square `n` have a representation. -/
def H1 : Prop := ∀ n : ℕ, Even n → ¬ IsSquare n → ∃ x y z w : ℕ, P n x y z w

/-- Odd non-square `n` other than `71, 85` have a representation. -/
def H2 : Prop := ∀ n : ℕ, Odd n → ¬ IsSquare n → n ≠ 71 → n ≠ 85 → ∃ x y z w : ℕ, P n x y z w

theorem chk71 : ∀ x < 9, ∀ y < 9, ∀ z < 9, ∀ w < 9, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 71 →
    ¬ IsSquare (9 * x ^ 2 + 16 * y ^ 2 + 24 * z ^ 2 + 48 * w ^ 2) := by decide +kernel

theorem chk85 : ∀ x < 10, ∀ y < 10, ∀ z < 10, ∀ w < 10, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 85 →
    ¬ IsSquare (9 * x ^ 2 + 16 * y ^ 2 + 24 * z ^ 2 + 48 * w ^ 2) := by decide +kernel

theorem lt_of_sq (n B v : ℕ) (hB : n < B ^ 2) (hv : v ^ 2 ≤ n) : v < B := by
  by_contra h; push Not at h
  have : B ^ 2 ≤ v ^ 2 := Nat.pow_le_pow_left h 2
  omega

theorem none_at (n B : ℕ) (hB : n < B ^ 2)
    (h : ∀ x < B, ∀ y < B, ∀ z < B, ∀ w < B, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n →
      ¬ IsSquare (9 * x ^ 2 + 16 * y ^ 2 + 24 * z ^ 2 + 48 * w ^ 2))
    (x y z w : ℕ) (hP : P n x y z w) : False := by
  obtain ⟨hs, he⟩ := hP
  refine h x (lt_of_sq n B x hB (by omega)) y (lt_of_sq n B y hB (by omega))
    z (lt_of_sq n B z hB (by omega)) w (lt_of_sq n B w hB (by omega)) he hs

theorem pos_iff (n : ℕ) : 0 < a n ↔ ∃ x y z w : ℕ, P n x y z w := by
  have hfin : {t : ℕ × ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2.1 t.2.2.2}.Finite := by
    refine Set.Finite.subset (Finset.range (n + 1) ×ˢ Finset.range (n + 1) ×ˢ
      Finset.range (n + 1) ×ˢ Finset.range (n + 1) : Finset (ℕ × ℕ × ℕ × ℕ)).finite_toSet ?_
    rintro ⟨x, y, z, w⟩ ⟨-, he⟩
    dsimp only at he
    have hx := Nat.le_self_pow two_ne_zero x
    have hy := Nat.le_self_pow two_ne_zero y
    have hz := Nat.le_self_pow two_ne_zero z
    have hw := Nat.le_self_pow two_ne_zero w
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
    omega
  unfold a
  rw [Set.ncard_pos hfin]
  constructor
  · rintro ⟨⟨x, y, z, w⟩, h⟩; exact ⟨x, y, z, w, h⟩
  · rintro ⟨x, y, z, w, h⟩; exact ⟨⟨x, y, z, w⟩, h⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a281659.main := by
  intro h1 h2 n
  rw [pos_iff]
  constructor
  · rintro ⟨x, y, z, w, hP⟩
    refine ⟨fun h => ?_, fun h => ?_⟩
    · subst h
      exact none_at 71 9 (by norm_num) chk71 x y z w hP
    · subst h
      exact none_at 85 10 (by norm_num) chk85 x y z w hP
  · rintro ⟨h71, h85⟩
    by_cases hsq : IsSquare n
    · obtain ⟨r, rfl⟩ := hsq
      refine ⟨r, 0, 0, 0, ⟨3 * r, by ring⟩, by ring⟩
    · rcases Nat.even_or_odd n with he | ho
      · exact h1 n he hsq
      · exact h2 n ho hsq h71 h85

end OMA.R_oeis_a281659_R1
