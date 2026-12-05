import OMAStatements.S_mse_823134
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_823134.main := by
  intro B h
  by_contra hc
  push_neg at hc
  choose! M hM using hc
  obtain ⟨p, q, hNp, hpq, hqB, hp, hq⟩ := h (3 + ∑ d ∈ Finset.range (B + 1), M d)
  have hp3 : 3 ≤ p := le_trans (Nat.le_add_right 3 _) hNp
  have hpodd : Odd p := hp.odd_of_ne_two (by omega)
  have hqodd : Odd q := hq.odd_of_ne_two (by omega)
  have hdpos : 0 < q - p := Nat.sub_pos_of_lt hpq
  have hdeven : Even (q - p) := Nat.Odd.sub_odd hqodd hpodd
  have hmem : q - p ∈ Finset.range (B + 1) := Finset.mem_range.mpr (by omega)
  have hle : M (q - p) ≤ ∑ d ∈ Finset.range (B + 1), M d :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
  have hpd : p + (q - p) = q := by omega
  have := hM (q - p) hdpos hqB hdeven p (by omega) hp
  rw [hpd] at this
  exact this hq
