import OMAStatements.S_wp_can_every_integer_be_written_as_a_sum_of_four_perfect_cubes

/-!
# Sums of four cubes: reduction to two residue classes

The target says that every integer is a sum of four integer cubes.

## What is proved in this file

Nine classical polynomial identities, each checked by `ring`, write every integer of the forms

  `6x`, `6x + 3`, `18x + 1`, `18x + 7`, `18x + 8`, `54x + 2`, `54x + 20`, `216x - 16`, `216x + 92`

as a sum of four cubes. Since `n ↦ -n` preserves sums of four cubes, the negatives of these forms
are covered too. A case analysis modulo `216` (lemmas `pos_cases`, `case2` and `main`) shows that
these forms and their negatives contain every integer except those in the classes

* `n ≡ ±38 (mod 108)`, and
* `n ≡ ±4 (mod 9)`.

## The hypotheses

* `H1`: every `n ≡ 38 (mod 108)` is a sum of four cubes. This is known: V. A. Demjanenko,
  *On sums of four cubes*, Izv. Vyssh. Uchebn. Zaved. Mat. 1966, no. 5, 64–69, proved that every
  integer not congruent to `±4` modulo `9` is a sum of four cubes, and `108x ± 38` is exactly the
  part of his theorem that the identities above do not reach. It has no machine-checked proof.
* `H2`: every `n ≡ 4 (mod 9)` is a sum of four cubes. This is the open part of the problem.

The classes `-38 (mod 108)` and `-4 (mod 9)` follow from `H1` and `H2` by negation, which is
done here. Nothing else is assumed.

## Reference

https://en.wikipedia.org/wiki/Sums_of_four_cubes_problem (the identities and their history).
-/

namespace OMA.R_wp_can_every_integer_be_written_as_a_sum_of_four_perfect_cubes_R1

/-- Known (Demjanenko 1966): every integer congruent to `38` modulo `108` is a sum of four
cubes. -/
def H1 : Prop :=
  ∀ n : ℤ, n % 108 = 38 → ∃ a b c d : ℤ, n = a ^ 3 + b ^ 3 + c ^ 3 + d ^ 3

/-- Open: every integer congruent to `4` modulo `9` is a sum of four cubes. -/
def H2 : Prop :=
  ∀ n : ℤ, n % 9 = 4 → ∃ a b c d : ℤ, n = a ^ 3 + b ^ 3 + c ^ 3 + d ^ 3

/-- Sums of four cubes are closed under negation. -/
lemma of_neg {n : ℤ} (h : ∃ a b c d : ℤ, -n = a ^ 3 + b ^ 3 + c ^ 3 + d ^ 3) :
    ∃ a b c d : ℤ, n = a ^ 3 + b ^ 3 + c ^ 3 + d ^ 3 := by
  obtain ⟨a, b, c, d, h⟩ := h
  exact ⟨-a, -b, -c, -d, by linear_combination (-1 : ℤ) * h⟩

lemma id6 (x : ℤ) : ∃ a b c d : ℤ, 6 * x = a ^ 3 + b ^ 3 + c ^ 3 + d ^ 3 :=
  ⟨x + 1, x - 1, -x, -x, by ring⟩

lemma id6_3 (x : ℤ) : ∃ a b c d : ℤ, 6 * x + 3 = a ^ 3 + b ^ 3 + c ^ 3 + d ^ 3 :=
  ⟨x, -x + 4, 2 * x - 5, -2 * x + 4, by ring⟩

lemma id18_1 (x : ℤ) : ∃ a b c d : ℤ, 18 * x + 1 = a ^ 3 + b ^ 3 + c ^ 3 + d ^ 3 :=
  ⟨2 * x + 14, -2 * x - 23, -3 * x - 26, 3 * x + 30, by ring⟩

lemma id18_7 (x : ℤ) : ∃ a b c d : ℤ, 18 * x + 7 = a ^ 3 + b ^ 3 + c ^ 3 + d ^ 3 :=
  ⟨x + 2, 6 * x - 1, 8 * x - 2, -9 * x + 2, by ring⟩

lemma id18_8 (x : ℤ) : ∃ a b c d : ℤ, 18 * x + 8 = a ^ 3 + b ^ 3 + c ^ 3 + d ^ 3 :=
  ⟨x - 5, -x + 14, -3 * x + 29, 3 * x - 30, by ring⟩

lemma id54_2 (x : ℤ) : ∃ a b c d : ℤ, 54 * x + 2 = a ^ 3 + b ^ 3 + c ^ 3 + d ^ 3 :=
  ⟨29484 * x ^ 2 + 2211 * x + 43, -29484 * x ^ 2 - 2157 * x - 41,
    9828 * x ^ 2 + 485 * x + 4, -9828 * x ^ 2 - 971 * x - 22, by ring⟩

lemma id54_20 (x : ℤ) : ∃ a b c d : ℤ, 54 * x + 20 = a ^ 3 + b ^ 3 + c ^ 3 + d ^ 3 :=
  ⟨3 * x - 11, -3 * x + 10, x + 2, -x + 7, by ring⟩

lemma id216_m16 (x : ℤ) : ∃ a b c d : ℤ, 216 * x - 16 = a ^ 3 + b ^ 3 + c ^ 3 + d ^ 3 :=
  ⟨14742 * x ^ 2 - 2157 * x + 82, -14742 * x ^ 2 + 2211 * x - 86,
    4914 * x ^ 2 - 971 * x + 44, -4914 * x ^ 2 + 485 * x - 8, by ring⟩

lemma id216_92 (x : ℤ) : ∃ a b c d : ℤ, 216 * x + 92 = a ^ 3 + b ^ 3 + c ^ 3 + d ^ 3 :=
  ⟨3 * x - 164, -3 * x + 160, x - 35, -x + 71, by ring⟩

/-- The class `2 (mod 18)`: identities for `54x + 2`, `54x + 20`, `216x + 92`, `216x - 16`,
and `H1` for the two remaining classes `38` and `146` modulo `216`. -/
lemma case2 (h1 : H1) (n : ℤ) (hn : n % 18 = 2) :
    ∃ a b c d : ℤ, n = a ^ 3 + b ^ 3 + c ^ 3 + d ^ 3 := by
  have h54 : n % 54 = 2 ∨ n % 54 = 20 ∨ n % 54 = 38 := by omega
  rcases h54 with h | h | h
  · obtain ⟨x, rfl⟩ : ∃ x : ℤ, n = 54 * x + 2 := ⟨n / 54, by omega⟩
    exact id54_2 x
  · obtain ⟨x, rfl⟩ : ∃ x : ℤ, n = 54 * x + 20 := ⟨n / 54, by omega⟩
    exact id54_20 x
  · have h216 : n % 216 = 38 ∨ n % 216 = 92 ∨ n % 216 = 146 ∨ n % 216 = 200 := by omega
    rcases h216 with h | h | h | h
    · exact h1 n (by omega)
    · obtain ⟨x, rfl⟩ : ∃ x : ℤ, n = 216 * x + 92 := ⟨n / 216, by omega⟩
      exact id216_92 x
    · exact h1 n (by omega)
    · obtain ⟨x, rfl⟩ : ∃ x : ℤ, n = 216 * x - 16 := ⟨n / 216 + 1, by omega⟩
      exact id216_m16 x

/-- The classes `1, 2, 7, 8 (mod 18)` and `4 (mod 9)`. -/
lemma pos_cases (h1 : H1) (h2 : H2) (n : ℤ)
    (hn : n % 18 = 1 ∨ n % 18 = 7 ∨ n % 18 = 8 ∨ n % 18 = 2 ∨ n % 9 = 4) :
    ∃ a b c d : ℤ, n = a ^ 3 + b ^ 3 + c ^ 3 + d ^ 3 := by
  rcases hn with h | h | h | h | h
  · obtain ⟨x, rfl⟩ : ∃ x : ℤ, n = 18 * x + 1 := ⟨n / 18, by omega⟩
    exact id18_1 x
  · obtain ⟨x, rfl⟩ : ∃ x : ℤ, n = 18 * x + 7 := ⟨n / 18, by omega⟩
    exact id18_7 x
  · obtain ⟨x, rfl⟩ : ∃ x : ℤ, n = 18 * x + 8 := ⟨n / 18, by omega⟩
    exact id18_8 x
  · exact case2 h1 n h
  · exact h2 n h

theorem main : H1 → H2 → type_of% @OMA.S_wp_can_every_integer_be_written_as_a_sum_of_four_perfect_cubes.main := by
  intro h1 h2 n
  have h6 : n % 6 = 0 ∨ n % 6 = 3 ∨
      (n % 18 = 1 ∨ n % 18 = 7 ∨ n % 18 = 8 ∨ n % 18 = 2 ∨ n % 9 = 4) ∨
      ((-n) % 18 = 1 ∨ (-n) % 18 = 7 ∨ (-n) % 18 = 8 ∨ (-n) % 18 = 2 ∨ (-n) % 9 = 4) := by
    omega
  rcases h6 with h | h | h | h
  · obtain ⟨x, rfl⟩ : ∃ x : ℤ, n = 6 * x := ⟨n / 6, by omega⟩
    exact id6 x
  · obtain ⟨x, rfl⟩ : ∃ x : ℤ, n = 6 * x + 3 := ⟨n / 6, by omega⟩
    exact id6_3 x
  · exact pos_cases h1 h2 n h
  · exact of_neg (pos_cases h1 h2 (-n) h)

end OMA.R_wp_can_every_integer_be_written_as_a_sum_of_four_perfect_cubes_R1
