import OMAStatements.S_oeis_a349954
import Mathlib

namespace V26A349954

open OMA.S_oeis_a349954

lemma hl : ∀ f c, halve f c ≤ c
  | 0, _ => le_rfl
  | f + 1, c => by
    simp only [halve]
    split_ifs
    exacts [(hl f _).trans (Nat.div_le_self _ _), le_rfl]

lemma lp : ∀ f m (d : ℤ) ct, (∃ j < f, R^[j] m = 1) → (m ≤ 1 → d ≤ 0) →
    loop f m d ct % 2 = (ct + if 0 < d then 1 else 0) % 2 := by
  intro f
  induction f with
  | zero => simp
  | succ f ih =>
    intro m d ct ⟨j, hj, h1⟩ hd
    rcases j with _ | j
    · simp at h1
      simp [loop, h1, not_lt.2 (hd h1.le)]
    have h2 : R^[j] (R m) = 1 := h1
    simp only [loop]
    by_cases h : m ≤ 1
    · simp [h, not_lt.2 (hd h)]
    have hm : ∀ e : R m ≤ 1, (R m : ℤ) < m := fun e => by omega
    rw [if_neg h]
    by_cases h' : ((R m : ℤ) - m) * d < 0
    · rw [if_pos h', ih _ _ _ ⟨j, by omega, h2⟩ fun e => by nlinarith [hm e]]
      have : d ≠ 0 := by rintro rfl; simp at h'
      split_ifs <;> omega
    · rw [if_neg h']
      exact ih _ _ _ ⟨j, by omega, h2⟩ fun e => by nlinarith [hm e]

end V26A349954

open V26A349954 OMA.S_oeis_a349954 in
theorem OMA.solution : type_of% @OMA.S_oeis_a349954.main := by
  intro n hn h
  have h0 : Nat.find h ≠ 0 := fun e => by
    have := Nat.find_spec h
    rw [e] at this
    simp at this
    omega
  obtain ⟨k, hk⟩ : ∃ k, 3 * (2 * n - 1) + 1 = k + 2 := ⟨6 * n - 4, by omega⟩
  have := hl k ((k + 2) / 2 / 2)
  simp only [a, dif_pos h, if_neg (show n ≠ 1 by omega)]
  rw [lp _ _ _ _ ⟨Nat.find h - 1, by omega, by
    rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]; exact Nat.find_spec h⟩
    fun _ => by omega]
  rw [R, oddPart, hk]
  simp only [halve]
  split_ifs <;> omega
