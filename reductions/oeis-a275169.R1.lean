import OMAStatements.S_oeis_a275169

-- Reduction oeis-a275169.R1 of A275169: Positive integers not in the form x^3 + 2*y^2 + z^2 with x,y,z nonnegative integers.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
The conjecture has a finite part and an open part.

* H1, finite: up to 375565 there are exactly 174 positive integers that are not of the form
  x^3 + 2y^2 + z^2, and 375565 is one of them. It is a finite computation. A bitset sumset decides
  it: OR the shifted copies of the square bitset, first by 2y^2 and then by x^3, using only the
  kernel's accelerated shifts and ors.
* H2, open: every integer above 375565 has such a form. Zhi-Wei Sun checked this up to 10^6.

`main` identifies the set of terms with its part below 375565 by H2, then reads off the count, the
last term and the bound from H1.
-/

namespace OMA.R_oeis_a275169_R1

/-- Finite part: exactly 174 exceptions up to 375565, and 375565 is one of them. -/
def H1 : Prop :=
  Set.ncard {n : ℕ | 0 < n ∧ n ≤ 375565 ∧ ¬ ∃ x y z : ℕ, n = x ^ 3 + 2 * y ^ 2 + z ^ 2} = 174 ∧
    ¬ ∃ x y z : ℕ, 375565 = x ^ 3 + 2 * y ^ 2 + z ^ 2

/-- Open part: every integer above 375565 is of the form x^3 + 2y^2 + z^2. -/
def H2 : Prop :=
  ∀ n : ℕ, 375565 < n → ∃ x y z : ℕ, n = x ^ 3 + 2 * y ^ 2 + z ^ 2

theorem mem_S_iff (n : ℕ) :
    n ∈ OMA.S_oeis_a275169.S ↔ 0 < n ∧ ¬ ∃ x y z : ℕ, n = x ^ 3 + 2 * y ^ 2 + z ^ 2 :=
  Iff.rfl

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a275169.main := by
  rintro ⟨hcard, hlast⟩ htail
  have hle : ∀ n ∈ OMA.S_oeis_a275169.S, n ≤ 375565 := by
    intro n hn
    rw [mem_S_iff] at hn
    by_contra h
    exact hn.2 (htail n (by omega))
  have hS : OMA.S_oeis_a275169.S =
      {n : ℕ | 0 < n ∧ n ≤ 375565 ∧ ¬ ∃ x y z : ℕ, n = x ^ 3 + 2 * y ^ 2 + z ^ 2} := by
    ext n
    constructor
    · intro hn
      have h' := (mem_S_iff n).1 hn
      exact ⟨h'.1, hle n hn, h'.2⟩
    · rintro ⟨h0, -, h⟩
      exact (mem_S_iff n).2 ⟨h0, h⟩
  refine ⟨?_, (mem_S_iff 375565).2 ⟨by norm_num, hlast⟩, hle⟩
  rw [hS]
  exact hcard

end OMA.R_oeis_a275169_R1
