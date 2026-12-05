import OMAStatements.S_oeis_a186447

-- Problem: oeis-a186447
-- Upstream: formal-conjectures :0 (declaration OMA.S_oeis_a186447.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace A186447

open OMA.S_oeis_a186447

theorem tbl_length (k : ℕ) : (tbl k).length = k + 2 := by
  induction k <;> simp_all [tbl]

theorem tbl_extend (k r : ℕ) (hr : r < k + 2) (d : ℕ) :
    (tbl (k + d)).getD r false = (tbl k).getD r false := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change (tbl (k + d) ++ [_]).getD r false = _
    rw [List.getD_append _ _ _ _ (by rw [tbl_length]; omega)]
    exact ih

theorem tbl_getD (k r : ℕ) (hr : r < k + 2) : (tbl k).getD r false = a r := by
  rw [← tbl_extend k r hr r, Nat.add_comm]
  exact tbl_extend r r (by omega) k

theorem new_bit (k : ℕ) : a (k + 2) = step (k + 2) (tbl k) := by
  calc
    a (k + 2) = (tbl (k + 1)).getD (k + 2) false := (tbl_getD _ _ (by omega)).symm
    _ = step (k + 2) (tbl k) := by
      rw [tbl, List.getD_append_right _ _ _ _ (by rw [tbl_length]), tbl_length, Nat.sub_self]
      rfl

theorem recurrence_of_false (n : ℕ) (hn : 2 ≤ n) (hz : a (n - 1) = false) :
    a n = xor (a (n / 3)) (a (n / 2)) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  rw [new_bit, step, tbl_getD k (k + 2 - 1) (by omega), hz]
  simp only [Bool.false_eq_true, if_false, Nat.add_zero]
  rw [tbl_getD k ((k + 2) / 3) (by omega), tbl_getD k ((k + 2) / 2) (by omega)]

theorem aligned_zero (j : ℕ) (hj : 7 ≤ j) (hm : j % 6 = 1)
    (h₀ : a (j - 2) = false) (h₁ : a (j - 1) = false) : a j = false := by
  have hprev := recurrence_of_false (j - 1) (by omega)
    (show a ((j - 1) - 1) = false by simpa [Nat.sub_sub] using h₀)
  have hdiv3 : (j - 1) / 3 = j / 3 := by omega
  have hdiv2 : (j - 1) / 2 = j / 2 := by omega
  rw [hdiv3, hdiv2] at hprev
  exact (recurrence_of_false j (by omega) h₁).trans (hprev.symm.trans h₁)

def word : List Bool := List.ofFn fun r : Fin 30 => decide (r.val % 5 = 4)

theorem no_occurrence (i : ℕ) (h : ∀ r : Fin word.length, a (i + r) = word.get r) : False := by
  let t := (i + 3) % 6
  have ht : t < 6 := Nat.mod_lt _ (by decide)
  have bit (d : ℕ) (hd : d < 5) : a (i + (5 * t + d)) = decide (d = 4) := by
    have hr : 5 * t + d < word.length := by simp [word]; omega
    simpa only [word, List.get_ofFn, Fin.val_cast, show (5 * t + d) % 5 = d by omega] using h ⟨5 * t + d, hr⟩
  let j := i + (5 * t + 4)
  have hm : j % 6 = 1 := by dsimp [j, t]; omega
  have hj : 7 ≤ j := by dsimp [j] at *; omega
  have h₀ : a (j - 2) = false := by
    rw [show j - 2 = i + (5 * t + 2) by dsimp [j]; omega]
    exact bit 2 (by decide)
  have h₁ : a (j - 1) = false := by
    rw [show j - 1 = i + (5 * t + 3) by rfl]
    exact bit 3 (by decide)
  have hone : a j = true := bit 4 (by decide)
  exact Bool.false_ne_true ((aligned_zero j hj hm h₀ h₁).symm.trans hone)

end A186447

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a186447.main) := by
  intro hall
  obtain ⟨i, hi⟩ := (hall A186447.word).nonempty
  exact A186447.no_occurrence i hi
