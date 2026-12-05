import OMAStatements.S_oeis_a275168

-- Reduction oeis-a275168.R1 of A275168: Positive integers not of the form x^3 + 3*y^2 + z^2 with x,y,z nonnegative integers.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
The conjecture has a finite part and an open part.

* H1, finite: up to 182842 there are exactly 150 positive integers that are not of the form
  x^3 + 3y^2 + z^2, and 182842 is one of them. It is a finite computation. A bitset sumset decides
  it: OR the shifted copies of the square bitset, first by 3y^2 and then by x^3, using only the
  kernel's accelerated shifts and ors. A numpy computation finds exactly these 150 exceptions
  below 2 * 10^7, matching the OEIS b-file.
* H2, open: every integer above 182842 has such a form.

`main` identifies the set of terms with its part below 182842 by H2, then reads off the count, the
last term and the bound from H1.
-/

namespace OMA.R_oeis_a275168_R1

/-- Finite part: exactly 150 exceptions up to 182842, and 182842 is one of them. -/
def H1 : Prop :=
  Set.ncard {n : ℕ | 0 < n ∧ n ≤ 182842 ∧ ¬ ∃ x y z : ℕ, n = x ^ 3 + 3 * y ^ 2 + z ^ 2} = 150 ∧
    ¬ ∃ x y z : ℕ, 182842 = x ^ 3 + 3 * y ^ 2 + z ^ 2

/-- Open part: every integer above 182842 is of the form x^3 + 3y^2 + z^2. -/
def H2 : Prop :=
  ∀ n : ℕ, 182842 < n → ∃ x y z : ℕ, n = x ^ 3 + 3 * y ^ 2 + z ^ 2

theorem rep_iff (n : ℕ) :
    OMA.S_oeis_a275168.Rep n ↔ ∃ x y z : ℕ, n = x ^ 3 + 3 * y ^ 2 + z ^ 2 :=
  Iff.rfl

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a275168.main := by
  rintro ⟨hcard, hlast⟩ htail
  have hS : {n : ℕ | 0 < n ∧ ¬ OMA.S_oeis_a275168.Rep n} =
      {n : ℕ | 0 < n ∧ n ≤ 182842 ∧ ¬ ∃ x y z : ℕ, n = x ^ 3 + 3 * y ^ 2 + z ^ 2} := by
    ext n
    simp only [Set.mem_setOf_eq, rep_iff]
    constructor
    · rintro ⟨h0, h⟩
      refine ⟨h0, ?_, h⟩
      by_contra hn
      exact h (htail n (by omega))
    · rintro ⟨h0, -, h⟩
      exact ⟨h0, h⟩
  refine ⟨?_, (rep_iff 182842).not.mpr hlast, fun n hn => (rep_iff n).mpr (htail n hn)⟩
  rw [hS]
  exact hcard

end OMA.R_oeis_a275168_R1
