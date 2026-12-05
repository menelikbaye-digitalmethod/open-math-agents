import OMAStatements.S_oeis_a270488

-- Reduction oeis-a270488.R1 of A270488: Number of ordered ways to write n = x^2 + y*(y+1) + z*(z^2+1), where x, y and z are nonnegative integers.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Split Sun's three conjectures on A270488 by `n` rather than by conjunct.

* `H1` (provable): all three conjectures for `n ≤ 10000`. Explicit representations certify this:
  two distinct ones for `n` outside the list of fifteen, one with `x > 0` for `n > 2`, and an
  exhaustive search of the box allowed by the equation for the fifteen listed values.
* `H2` (open): every `n > 10000` has two distinct representations with `x > 0`. Up to `2·10^6`
  the only failures are `32` values of `n`, the largest being `5752`.

`main` settles the tail. Every coordinate of a representation of `n` is at most `n`, so the set
counted by `a n` is finite, and two distinct elements give `1 < a n`. Then `a n ≠ 1`, `n` is not in
the list, and the representation with `x > 0` gives the third conjecture.
-/

namespace OMA.R_oeis_a270488_R1

open OMA.S_oeis_a270488

/-- All three conjectures for `n ≤ 10000`. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 10000 →
    0 < a n ∧
    (a n = 1 ↔
      n ∈ ({0, 1, 5, 7, 19, 35, 54, 62, 63, 197, 285, 339, 479, 505, 917} : Finset ℕ)) ∧
    (2 < n → ∃ x y z : ℕ, 0 < x ∧ x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = n)

/-- Every `n > 10000` has two distinct representations with `x > 0`. -/
def H2 : Prop :=
  ∀ n : ℕ, 10000 < n → ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = n ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = n

/-- The set counted by `a n` is finite: every coordinate is at most `n`. -/
theorem sols_finite (n : ℕ) :
    {t : ℕ × ℕ × ℕ | t.1 ^ 2 + t.2.1 * (t.2.1 + 1) + t.2.2 * (t.2.2 ^ 2 + 1) = n}.Finite := by
  apply (Finset.finite_toSet
    (Finset.range (n + 1) ×ˢ Finset.range (n + 1) ×ˢ Finset.range (n + 1))).subset
  rintro ⟨x, y, z⟩ hmem
  have h : x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = n := hmem
  have hx : x ≤ x ^ 2 := Nat.le_self_pow (by norm_num) x
  have hy : y ≤ y * (y + 1) := Nat.le_mul_of_pos_right y (by omega)
  have hz : z ≤ z * (z ^ 2 + 1) := Nat.le_mul_of_pos_right z (by positivity)
  simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
  refine ⟨?_, ?_, ?_⟩ <;> omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a270488.main := by
  intro h1 h2
  have tail : ∀ n : ℕ, 10000 < n →
      1 < a n ∧ ∃ x y z : ℕ, 0 < x ∧ x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = n := by
    intro n hn
    obtain ⟨x, y, z, x', y', z', hx, -, hne, he, he'⟩ := h2 n hn
    refine ⟨?_, x, y, z, hx, he⟩
    unfold a
    rw [Set.one_lt_ncard (sols_finite n)]
    exact ⟨(x, y, z), he, (x', y', z'), he', hne⟩
  refine ⟨fun n => ?_, fun n => ?_, fun n hn => ?_⟩
  · by_cases hn : n ≤ 10000
    · exact (h1 n hn).1
    · have := (tail n (by omega)).1
      omega
  · by_cases hn : n ≤ 10000
    · exact (h1 n hn).2.1
    · have := (tail n (by omega)).1
      constructor
      · intro h
        omega
      · intro hL
        simp only [Finset.mem_insert, Finset.mem_singleton] at hL
        omega
  · by_cases hn' : n ≤ 10000
    · exact (h1 n hn').2.2 hn
    · exact (tail n (by omega)).2

end OMA.R_oeis_a270488_R1
