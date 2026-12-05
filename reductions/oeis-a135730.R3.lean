import OMAStatements.S_oeis_a135730
import Mathlib.Tactic

/-!
# Reduction oeis-a135730.R3: the 3x - 1 problem outside the three expanding classes

The target says that every `n ≥ 1` reaches `1`, `5` or `17` under the map of A001281,
`x ↦ 3x - 1` on odd `x` and `x ↦ x / 2` on even `x`.

`main` proves the statement for 13 of the 16 residue classes modulo 16 by strong induction.  The
three classes left over, `n ≡ 1, 5, 9 (mod 16)`, are the hypotheses `H1`, `H2`, `H3`.  Every
`n` in the other 13 classes has an iterate strictly smaller than `n`, uniformly in the class:

* `n ≡ 0, 2, ..., 14 (mod 16)` (even): one step gives `n / 2 < n`;
* `n ≡ 3, 7, 11, 15 (mod 16)`: three steps give `(3n - 1) / 4 < n` - the intermediate values
  `3n - 1` and `(3n - 1) / 2` are both even;
* `n ≡ 13 (mod 16)`: six steps give `9a + 7 < 16a + 13` for `n = 16a + 13`.

So the strong induction handles those classes from the induction hypothesis alone.  The three
residual classes are exactly where the map first expands: for odd `n` the maps sends `n` to
`3n - 1`, and if `n ≡ 1 (mod 4)` then `(3n - 1) / 2` is again odd and about `3n / 2 > n`.  This
is the expanding regime of the 3x - 1 problem, and it is what the three hypotheses state.

The finite part `n < 1000` is an independent step (`oeis-a135730.R2.H1`); no orbit starting at
`n ≤ 200000` was found outside the three cycles.
-/

-- Credit: @hafidh561

namespace OMA.R_oeis_a135730_R3

open OMA.S_oeis_a135730

/-- Starting values `n ≡ 1 (mod 16)` reach `1`, `5` or `17`. -/
def H1 : Prop := ∀ n : ℕ, n % 16 = 1 → ∃ k : ℕ,
    threexMinusOne^[k] n = 1 ∨ threexMinusOne^[k] n = 5 ∨ threexMinusOne^[k] n = 17

/-- Starting values `n ≡ 5 (mod 16)` reach `1`, `5` or `17`. -/
def H2 : Prop := ∀ n : ℕ, n % 16 = 5 → ∃ k : ℕ,
    threexMinusOne^[k] n = 1 ∨ threexMinusOne^[k] n = 5 ∨ threexMinusOne^[k] n = 17

/-- Starting values `n ≡ 9 (mod 16)` reach `1`, `5` or `17`. -/
def H3 : Prop := ∀ n : ℕ, n % 16 = 9 → ∃ k : ℕ,
    threexMinusOne^[k] n = 1 ∨ threexMinusOne^[k] n = 5 ∨ threexMinusOne^[k] n = 17

lemma step_even {n : ℕ} (h : n % 2 = 0) : threexMinusOne n = n / 2 := by
  have h1 : ¬ (n % 2 = 1) := by omega
  simp [threexMinusOne, h1]

lemma step_odd {n : ℕ} (h : n % 2 = 1) : threexMinusOne n = 3 * n - 1 := by
  simp [threexMinusOne, h]

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a135730.main := by
  intro h1 h2 h3 n hn
  revert hn
  refine Nat.strong_induction_on n ?_
  intro n ih hn
  have hlt : n % 16 < 16 := Nat.mod_lt n (by norm_num)
  obtain h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h :
      n % 16 = 0 ∨ n % 16 = 1 ∨ n % 16 = 2 ∨ n % 16 = 3 ∨
      n % 16 = 4 ∨ n % 16 = 5 ∨ n % 16 = 6 ∨ n % 16 = 7 ∨
      n % 16 = 8 ∨ n % 16 = 9 ∨ n % 16 = 10 ∨ n % 16 = 11 ∨
      n % 16 = 12 ∨ n % 16 = 13 ∨ n % 16 = 14 ∨ n % 16 = 15 := by omega
  · obtain ⟨a, rfl⟩ : ∃ a, n = 16 * a := ⟨n / 16, by omega⟩
    have hm : threexMinusOne (16 * a) = 8 * a := by
      rw [step_even (by omega)]
      omega
    obtain ⟨k, hk⟩ := ih (8 * a) (by omega) (by omega)
    exact ⟨k + 1, by rw [Function.iterate_succ_apply, hm]; exact hk⟩
  · exact h1 n h
  · obtain ⟨a, rfl⟩ : ∃ a, n = 16 * a + 2 := ⟨n / 16, by omega⟩
    have hm : threexMinusOne (16 * a + 2) = 8 * a + 1 := by
      rw [step_even (by omega)]
      omega
    obtain ⟨k, hk⟩ := ih (8 * a + 1) (by omega) (by omega)
    exact ⟨k + 1, by rw [Function.iterate_succ_apply, hm]; exact hk⟩
  · obtain ⟨a, rfl⟩ : ∃ a, n = 16 * a + 3 := ⟨n / 16, by omega⟩
    have h0 : threexMinusOne (16 * a + 3) = 48 * a + 8 := by
      rw [step_odd (by omega)]
      omega
    have h1 : threexMinusOne (48 * a + 8) = 24 * a + 4 := by
      rw [step_even (by omega)]
      omega
    have h2 : threexMinusOne (24 * a + 4) = 12 * a + 2 := by
      rw [step_even (by omega)]
      omega
    have hm : threexMinusOne^[3] (16 * a + 3) = 12 * a + 2 := by
      change threexMinusOne (threexMinusOne (threexMinusOne (16 * a + 3))) = 12 * a + 2
      rw [h0, h1, h2]
    obtain ⟨k, hk⟩ := ih (12 * a + 2) (by omega) (by omega)
    exact ⟨k + 3, by rw [Function.iterate_add_apply, hm]; exact hk⟩
  · obtain ⟨a, rfl⟩ : ∃ a, n = 16 * a + 4 := ⟨n / 16, by omega⟩
    have hm : threexMinusOne (16 * a + 4) = 8 * a + 2 := by
      rw [step_even (by omega)]
      omega
    obtain ⟨k, hk⟩ := ih (8 * a + 2) (by omega) (by omega)
    exact ⟨k + 1, by rw [Function.iterate_succ_apply, hm]; exact hk⟩
  · exact h2 n h
  · obtain ⟨a, rfl⟩ : ∃ a, n = 16 * a + 6 := ⟨n / 16, by omega⟩
    have hm : threexMinusOne (16 * a + 6) = 8 * a + 3 := by
      rw [step_even (by omega)]
      omega
    obtain ⟨k, hk⟩ := ih (8 * a + 3) (by omega) (by omega)
    exact ⟨k + 1, by rw [Function.iterate_succ_apply, hm]; exact hk⟩
  · obtain ⟨a, rfl⟩ : ∃ a, n = 16 * a + 7 := ⟨n / 16, by omega⟩
    have h0 : threexMinusOne (16 * a + 7) = 48 * a + 20 := by
      rw [step_odd (by omega)]
      omega
    have h1 : threexMinusOne (48 * a + 20) = 24 * a + 10 := by
      rw [step_even (by omega)]
      omega
    have h2 : threexMinusOne (24 * a + 10) = 12 * a + 5 := by
      rw [step_even (by omega)]
      omega
    have hm : threexMinusOne^[3] (16 * a + 7) = 12 * a + 5 := by
      change threexMinusOne (threexMinusOne (threexMinusOne (16 * a + 7))) = 12 * a + 5
      rw [h0, h1, h2]
    obtain ⟨k, hk⟩ := ih (12 * a + 5) (by omega) (by omega)
    exact ⟨k + 3, by rw [Function.iterate_add_apply, hm]; exact hk⟩
  · obtain ⟨a, rfl⟩ : ∃ a, n = 16 * a + 8 := ⟨n / 16, by omega⟩
    have hm : threexMinusOne (16 * a + 8) = 8 * a + 4 := by
      rw [step_even (by omega)]
      omega
    obtain ⟨k, hk⟩ := ih (8 * a + 4) (by omega) (by omega)
    exact ⟨k + 1, by rw [Function.iterate_succ_apply, hm]; exact hk⟩
  · exact h3 n h
  · obtain ⟨a, rfl⟩ : ∃ a, n = 16 * a + 10 := ⟨n / 16, by omega⟩
    have hm : threexMinusOne (16 * a + 10) = 8 * a + 5 := by
      rw [step_even (by omega)]
      omega
    obtain ⟨k, hk⟩ := ih (8 * a + 5) (by omega) (by omega)
    exact ⟨k + 1, by rw [Function.iterate_succ_apply, hm]; exact hk⟩
  · obtain ⟨a, rfl⟩ : ∃ a, n = 16 * a + 11 := ⟨n / 16, by omega⟩
    have h0 : threexMinusOne (16 * a + 11) = 48 * a + 32 := by
      rw [step_odd (by omega)]
      omega
    have h1 : threexMinusOne (48 * a + 32) = 24 * a + 16 := by
      rw [step_even (by omega)]
      omega
    have h2 : threexMinusOne (24 * a + 16) = 12 * a + 8 := by
      rw [step_even (by omega)]
      omega
    have hm : threexMinusOne^[3] (16 * a + 11) = 12 * a + 8 := by
      change threexMinusOne (threexMinusOne (threexMinusOne (16 * a + 11))) = 12 * a + 8
      rw [h0, h1, h2]
    obtain ⟨k, hk⟩ := ih (12 * a + 8) (by omega) (by omega)
    exact ⟨k + 3, by rw [Function.iterate_add_apply, hm]; exact hk⟩
  · obtain ⟨a, rfl⟩ : ∃ a, n = 16 * a + 12 := ⟨n / 16, by omega⟩
    have hm : threexMinusOne (16 * a + 12) = 8 * a + 6 := by
      rw [step_even (by omega)]
      omega
    obtain ⟨k, hk⟩ := ih (8 * a + 6) (by omega) (by omega)
    exact ⟨k + 1, by rw [Function.iterate_succ_apply, hm]; exact hk⟩
  · obtain ⟨a, rfl⟩ : ∃ a, n = 16 * a + 13 := ⟨n / 16, by omega⟩
    have h0 : threexMinusOne (16 * a + 13) = 48 * a + 38 := by
      rw [step_odd (by omega)]
      omega
    have h1 : threexMinusOne (48 * a + 38) = 24 * a + 19 := by
      rw [step_even (by omega)]
      omega
    have h2 : threexMinusOne (24 * a + 19) = 72 * a + 56 := by
      rw [step_odd (by omega)]
      omega
    have h3 : threexMinusOne (72 * a + 56) = 36 * a + 28 := by
      rw [step_even (by omega)]
      omega
    have h4 : threexMinusOne (36 * a + 28) = 18 * a + 14 := by
      rw [step_even (by omega)]
      omega
    have h5 : threexMinusOne (18 * a + 14) = 9 * a + 7 := by
      rw [step_even (by omega)]
      omega
    have hm : threexMinusOne^[6] (16 * a + 13) = 9 * a + 7 := by
      change threexMinusOne (threexMinusOne (threexMinusOne (threexMinusOne (threexMinusOne (threexMinusOne (16 * a + 13)))))) = 9 * a + 7
      rw [h0, h1, h2, h3, h4, h5]
    obtain ⟨k, hk⟩ := ih (9 * a + 7) (by omega) (by omega)
    exact ⟨k + 6, by rw [Function.iterate_add_apply, hm]; exact hk⟩
  · obtain ⟨a, rfl⟩ : ∃ a, n = 16 * a + 14 := ⟨n / 16, by omega⟩
    have hm : threexMinusOne (16 * a + 14) = 8 * a + 7 := by
      rw [step_even (by omega)]
      omega
    obtain ⟨k, hk⟩ := ih (8 * a + 7) (by omega) (by omega)
    exact ⟨k + 1, by rw [Function.iterate_succ_apply, hm]; exact hk⟩
  · obtain ⟨a, rfl⟩ : ∃ a, n = 16 * a + 15 := ⟨n / 16, by omega⟩
    have h0 : threexMinusOne (16 * a + 15) = 48 * a + 44 := by
      rw [step_odd (by omega)]
      omega
    have h1 : threexMinusOne (48 * a + 44) = 24 * a + 22 := by
      rw [step_even (by omega)]
      omega
    have h2 : threexMinusOne (24 * a + 22) = 12 * a + 11 := by
      rw [step_even (by omega)]
      omega
    have hm : threexMinusOne^[3] (16 * a + 15) = 12 * a + 11 := by
      change threexMinusOne (threexMinusOne (threexMinusOne (16 * a + 15))) = 12 * a + 11
      rw [h0, h1, h2]
    obtain ⟨k, hk⟩ := ih (12 * a + 11) (by omega) (by omega)
    exact ⟨k + 3, by rw [Function.iterate_add_apply, hm]; exact hk⟩

end OMA.R_oeis_a135730_R3
