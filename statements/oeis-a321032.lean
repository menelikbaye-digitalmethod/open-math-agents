import Mathlib

/-!
# OEIS A321032: binary words of length 3n built by inserting triples

Source: https://oeis.org/A321032
Credit: Sudharsan Rajendiran

A321032(n), for `n ≥ 2`, is the number of words of length `3n` such that both letters of the binary
alphabet occur at least once and are introduced in ascending order, and which can be built by
repeatedly inserting triples (`aaa` or `bbb`) into the initially empty word. Mikhail Smirnov
conjectured (Oct 15 2026) that the g.f. `A(x)` satisfies
`(1-x)^3(1-8x)A^3 + (1-x)^2(2-11x-12x^2)A^2 + (1-x)(1-4x-12x^2-6x^3)A = x^2(3+3x+x^2)`
and that for `n ≥ 5`,
`2n(2n-1)a(n) - (71n^2-112n+48)a(n-1) + 3(131n^2-391n+296)a(n-2) - 72(3n-8)(3n-7)a(n-3)`
`= 7(46n^2-311n+456)`. We state both. The g.f. is `Sum_{n ≥ 2} a(n) x^n`; the definition below
gives `a(0) = a(1) = 0` (no word of length `0` or `3` contains both letters), so the series is
`PowerSeries.mk a`, and the identity is stated over `ℚ`.

Conventions: the alphabet is `Fin 2` with `a = 0 < b = 1`; a word of length `3n` is
`w : Fin (3 * n) → Fin 2`. A list is built by triple insertions if it is reachable from `[]` by the
reflexive-transitive closure of the step `p ++ s ↦ p ++ [c, c, c] ++ s`. Introduced in ascending order
means every occurrence of `1` is preceded by an occurrence of `0`.
-/

namespace OMA.S_oeis_a321032

/-- One insertion step: insert a triple `c c c` of equal letters anywhere in the word. -/
def Step (u v : List (Fin 2)) : Prop :=
  ∃ p s : List (Fin 2), ∃ c : Fin 2, u = p ++ s ∧ v = p ++ [c, c, c] ++ s

/-- A word can be built by repeatedly inserting triples into the empty word. -/
def Built (w : List (Fin 2)) : Prop :=
  Relation.ReflTransGen Step [] w

/-- The word uses both letters, introduced in ascending order (`0` first). -/
def Ascending {m : ℕ} (w : Fin m → Fin 2) : Prop :=
  (∃ i, w i = 0) ∧ (∃ i, w i = 1) ∧ ∀ i, w i = 1 → ∃ j, j < i ∧ w j = 0

open Classical in
/-- A321032(n): the number of binary words of length `3n` using both letters, introduced in
ascending order, that can be built by inserting triples into the empty word. -/
noncomputable def a (n : ℕ) : ℕ :=
  (Finset.univ.filter fun w : Fin (3 * n) → Fin 2 => Ascending w ∧ Built (List.ofFn w)).card

/-- The generating function `A(x) = Sum_n a(n) x^n` over `ℚ`. -/
noncomputable def A : PowerSeries ℚ :=
  PowerSeries.mk fun n => (a n : ℚ)

open PowerSeries in
theorem main :
    ((1 - X) ^ 3 * (1 - 8 * X) * A ^ 3 + (1 - X) ^ 2 * (2 - 11 * X - 12 * X ^ 2) * A ^ 2 +
        (1 - X) * (1 - 4 * X - 12 * X ^ 2 - 6 * X ^ 3) * A =
      X ^ 2 * (3 + 3 * X + X ^ 2)) ∧
      ∀ n : ℕ, 5 ≤ n →
        2 * (n : ℤ) * (2 * n - 1) * a n - (71 * (n : ℤ) ^ 2 - 112 * n + 48) * a (n - 1)
            + 3 * (131 * (n : ℤ) ^ 2 - 391 * n + 296) * a (n - 2)
            - 72 * (3 * (n : ℤ) - 8) * (3 * n - 7) * a (n - 3) =
          7 * (46 * (n : ℤ) ^ 2 - 311 * n + 456) := by
  sorry

end OMA.S_oeis_a321032
