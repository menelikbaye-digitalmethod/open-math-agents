import OMAStatements.S_oeis_a131971

/-!
# Reduction oeis-a131971.R1

A131971: `a(0) = a(1) = a(2) = 1`, `a(n) = (a(n-1) + a(n-2) + a(n-3)) mod n`.

The target is the conjunction of two Brockhaus-type statements for this chaotic orbit:
(1) every `k` occurs at every scale, and (2) runs of arbitrary length with no reduction.

This file proves the two finite base cases in the kernel and leaves the two tails as steps:

* the values `0, 1, 2, 3` occur at indices `12, 21, 11, 8`, so part (1) is discharged for
  `k ≤ 3` and `N ≤ 8` (the witness index only has to be `≥ N`);
* `a(4) = a(3) + a(2) + a(1)`, `a(5) = a(4) + a(3) + a(2)`, `a(6) = a(5) + a(4) + a(3)`,
  so the run at `g = 3` has length `3`, discharging part (2) for `k ≤ 3`.

Thus `H1` is part (1) for `k > 3` or `N > 8`, and `H2` is part (2) for `k > 3`. Everything
below `k = 3` is proved here, so no finite range is left as a hypothesis.
-/

open OMA.S_oeis_a131971

namespace OMA.R_oeis_a131971_R1

/-- Part (1) outside the finite rectangle `k ≤ 3`, `N ≤ 8`. -/
def H1 : Prop := ∀ k N : ℕ, (3 < k ∨ 8 < N) → ∃ i : ℕ, N ≤ i ∧ a i = k

/-- Part (2) for run lengths `k > 3`. -/
def H2 : Prop := ∀ k : ℕ, 3 < k → ∃ g : ℕ, 2 ≤ g ∧ ∀ h : ℕ, 1 ≤ h → h ≤ k →
  a (g + h) = a (g + h - 1) + a (g + h - 2) + a (g + h - 3)

/-- The run at `g = 3` has length `3`: no reduction happens at `n = 4, 5, 6`. -/
lemma run3 :
    ∀ h : ℕ, 1 ≤ h → h ≤ 3 → a (3 + h) = a (3 + h - 1) + a (3 + h - 2) + a (3 + h - 3) := by
  intro h h1 h2
  interval_cases h <;> decide +kernel

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a131971.main := by
  intro hP hQ
  constructor
  · intro k N
    by_cases hk : k ≤ 3
    · by_cases hN : N ≤ 8
      · have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
        rcases hk' with h0 | h1 | h2 | h3
        · rw [h0]; exact ⟨12, by omega, by decide +kernel⟩
        · rw [h1]; exact ⟨21, by omega, by decide +kernel⟩
        · rw [h2]; exact ⟨11, by omega, by decide +kernel⟩
        · rw [h3]; exact ⟨8, by omega, by decide +kernel⟩
      · exact hP k N (Or.inr (by omega))
    · exact hP k N (Or.inl (by omega))
  · intro k
    by_cases hk : k ≤ 3
    · exact ⟨3, by omega, fun h hh1 hhk => run3 h hh1 (by omega)⟩
    · exact hQ k (by omega)

end OMA.R_oeis_a131971_R1
