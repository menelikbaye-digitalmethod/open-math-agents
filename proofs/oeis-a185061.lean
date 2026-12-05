import OMAStatements.S_oeis_a185061
open OMA.S_oeis_a185061

lemma R : ∀ n : ℕ, ∃ t i, i ≤ 2 * t + 1 ∧ n = t * (t + 1) + i
  | 0 => ⟨0, 0, by simp⟩
  | n + 1 =>
    let ⟨t, i, hi, h⟩ := R n
    if hi' : i < 2 * t + 1 then ⟨t, i + 1, hi', h ▸ rfl⟩ else ⟨t + 1, 0, by omega, by grind⟩

lemma L (n t i) (_ : i ≤ 2 * t + 1) (_ : n = t * (t + 1) + i) :
    b n = if i = 2 * t then 2 * t + 1 else 2 * t + 2 := by
  rcases t with _ | s <;> rcases n with _ | _ | m <;> try grind [b]
  by_cases h : i < 2
  · rw [b, L m s (2 * s + i) ?_ ?_, L _ s 1 ?_ ?_] <;> grind
  · rw [b, L m (s + 1) (i - 2) ?_ ?_, L _ s (i - 2) ?_ ?_] <;> grind
decreasing_by all_goals grind

theorem OMA.solution : type_of% @OMA.S_oeis_a185061.main := by
  intro n _ hex
  obtain ⟨t, i, hi, h⟩ := R (sInf {m | b m = n})
  have := Nat.sInf_mem (s := {m | b m = n}) hex
  have := L _ t i hi h
  have := L _ t 0 (by omega) rfl
  have := @Nat.sInf_le {m | b m = n} (t * (t + 1))
  grind [a]
