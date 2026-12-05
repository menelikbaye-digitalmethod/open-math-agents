import OMAReductions.R_oeis_a039508_R1_H2_R1
import Mathlib

/-! For `x = 8192 q + r` the `3x + 5` step acts on the pair `(8192, r)` while the coefficient of `q` is
even; after 21 steps every class is linear in `q` and below `x`. -/

theorem OMA.A039508.s (x q c : ℕ) (hx : x % 2 = 0) : OMA.S_oeis_a039508.T (x * q + c) =
    if c % 2 = 0 then x / 2 * q + c / 2 else 3 * x * q + (3 * c + 5) := by
  obtain ⟨y, rfl⟩ : ∃ y, x = 2 * y := ⟨x / 2, by omega⟩
  have e : 2 * y / 2 = y := by omega
  simp only [OMA.S_oeis_a039508.T, e, mul_assoc]
  generalize y * q = t
  split_ifs <;> omega

theorem OMA.solution : OMA.R_oeis_a039508_R1_H2_R1.H2 := by
  intro n _ _ h
  have e := Nat.div_add_mod n 8192
  generalize n / 8192 = q at e
  generalize n % 8192 = r at e h
  subst e
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
  exact ⟨21, .inl (by simp [Function.iterate_succ_apply', OMA.A039508.s]; omega)⟩
