import OMAStatements.S_oeis_a115792

open OMA.S_oeis_a115792

def c (n : ℕ) : ℤ := (T n + 2 : ℤ) / 4

lemma a_eq (n : ℕ) : a (n + 2) = c (n + 2) := by
  have : 1 ≤ T (n + 2) := by induction n <;> simp [T] at *; omega
  unfold a c
  generalize T (n + 2) = k at *
  obtain ⟨_, _⟩ : 4 * ((k + 2 : ℤ) / 4) ≤ k + 2 ∧ (k : ℤ) ≤ 4 * ((k + 2) / 4) + 1 := by omega
  rw [Int.ceil_eq_iff, lt_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  qify at *
  constructor <;> nlinarith

lemma k8 (n : ℕ) : c (n + 8) = c n + 3 * T n + 5 * T (n + 1) + 6 * T (n + 2) := by
  simp +arith [c, T]
  omega

lemma window (n : ℕ) :
    c (n + 10) - c (n + 8) - 2 * c (n + 7) - 2 * c (n + 6) - 2 * c (n + 5) - 2 * c (n + 4)
      - 2 * c (n + 3) - 3 * c (n + 2) - 2 * c (n + 1) - c n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp +arith [k8, T] at *; omega

theorem OMA.solution : type_of% @OMA.S_oeis_a115792.main := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp [a_eq]
  linarith [window (k + 2)]
