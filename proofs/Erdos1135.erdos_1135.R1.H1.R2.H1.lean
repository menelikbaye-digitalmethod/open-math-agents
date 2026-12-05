import OMAReductions.R_Erdos1135_erdos_1135_R1_H1_R2
import Mathlib

/-! For `n = 1024 q + r` the Collatz step acts on the pair `(1024, r)` while the coefficient of `q` is even;
after 16 steps every class is linear in `q` and below `n`. -/

theorem OMA.C1135.s (x q c : ℕ) (hx : x % 2 = 0) : CollatzConjecture.collatzStep (x * q + c) =
    if c % 2 = 0 then x / 2 * q + c / 2 else 3 * x * q + (3 * c + 1) := by
  obtain ⟨y, rfl⟩ : ∃ y, x = 2 * y := ⟨x / 2, by omega⟩
  have e : 2 * y / 2 = y := by omega
  simp only [CollatzConjecture.collatzStep, Nat.even_iff, e, mul_assoc]
  generalize y * q = t
  split_ifs <;> omega

theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R1_H1_R2.H1 := by
  intro n _ _ _ h
  have e := Nat.div_add_mod n 1024
  generalize n / 1024 = q at e
  generalize n % 1024 = r at e h
  subst e
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
  exact ⟨16, by simp [Function.iterate_succ_apply', OMA.C1135.s]; omega⟩

