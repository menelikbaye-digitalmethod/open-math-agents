import OMAStatements.S_oeis_a321992
import Mathlib

/-!
The statement fails at `n = 2`. There `prime 2 = 3`, the order of `2` modulo `3` is `2`, and
the least prime `q ≠ 3` with `2 ^ (q - 1) ≡ 1 (mod 3)` is `5` (the prime `2` fails, since
`2 ^ 1 = 2`). So the statement would say `5 < 4`.
-/

open OMA.S_oeis_a321992 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a321992.main) := by
  intro h
  have h2 := h 2 le_rfl
  have hp : prime 2 = 3 := by
    unfold prime
    exact Nat.nth_prime_one_eq_three
  have ho : A014664 2 = 2 := by
    unfold A014664
    rw [hp]
    exact orderOf_eq_prime (by decide) (by decide)
  rw [ho] at h2
  unfold a at h2
  rw [hp] at h2
  have hne : {q : ℕ | q.Prime ∧ q ≠ 3 ∧ 2 ^ (q - 1) ≡ 1 [MOD 3]}.Nonempty :=
    ⟨5, by norm_num, by norm_num, by decide⟩
  have hmem := Nat.sInf_mem hne
  obtain ⟨hq, hq3, hmod⟩ := hmem
  have hlt : sInf {q : ℕ | q.Prime ∧ q ≠ 3 ∧ 2 ^ (q - 1) ≡ 1 [MOD 3]} < 4 := by
    norm_num at h2
    exact h2
  generalize sInf {q : ℕ | q.Prime ∧ q ≠ 3 ∧ 2 ^ (q - 1) ≡ 1 [MOD 3]} = q at hq hq3 hmod hlt
  interval_cases q
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hmod (by decide)
  · exact hq3 rfl
