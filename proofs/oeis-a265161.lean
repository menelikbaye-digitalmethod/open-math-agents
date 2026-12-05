import OMAStatements.S_oeis_a265161
import Mathlib

/-!
# A265161: Conjecture 2 fails at `n = k = 1`

`A005836(1) = 0`, since `0` has no base-3 digit `2`. So `A(1,1) = 3 + 5 + 9 · 0 = 8`. Every element
of the set generated from `1` by `x ↦ 3x - 2` and `x ↦ 3x + 1` is at least `1`, so
`A191107(1) = 1`, and `A191107(1) · 3 - 1 = 2 ≠ 8`.
-/

namespace OMA.P265161

open OMA.S_oeis_a265161

lemma A005836_one : A005836 1 = 0 :=
  Nat.nth_zero_of_zero (p := fun m => 2 ∉ Nat.digits 3 m) (by simp)

lemma A_one_one : A 1 1 = 8 := by
  unfold A A265159
  rw [show 2 ^ (1 - 1) * (2 * 1 - 1) = 1 by norm_num, A005836_one]
  norm_num

lemma pos_of_mem {x : ℕ} (h : InA191107 x) : 1 ≤ x := by
  induction h with
  | base => exact le_rfl
  | step1 _ ih => omega
  | step2 _ ih => omega

lemma A191107_one : A191107 1 = 1 := by
  unfold A191107
  rw [show 1 - 1 = 0 from rfl, Nat.nth_zero]
  exact le_antisymm (Nat.sInf_le InA191107.base)
    (le_csInf ⟨1, InA191107.base⟩ fun x hx => pos_of_mem hx)

theorem not_main :
    ¬ (∀ n : ℕ, 1 ≤ n → ∀ k : ℕ, 1 ≤ k → (A n k : ℤ) = (A191107 n : ℤ) * 3 ^ k - 1) := by
  intro h
  have := h 1 le_rfl 1 le_rfl
  rw [A_one_one, A191107_one] at this
  norm_num at this

end OMA.P265161

theorem OMA.solution : type_of% @OMA.S_oeis_a265161.main := OMA.P265161.not_main
