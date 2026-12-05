import OMAStatements.S_oeis_a323013

-- Problem: A323013: Zorach-type additive triangle with Fibonacci first column

namespace OMA.A323013

open OMA.S_oeis_a323013

lemma col_even (m : ℕ) : col (2 * m + 2) = Nat.fib (3 * m + 3) := by
  unfold col
  rw [if_pos (by omega)]
  congr 1
  omega

lemma col_odd (m : ℕ) : col (2 * m + 1) = Nat.fib (3 * m + 2) := by
  unfold col
  rw [if_neg (by omega)]
  congr 1
  omega

lemma key (v i : ℕ) (h1 : Nat.fib i ≤ v) :
    ∀ i' : ℕ, v < Nat.fib i' → Nat.fib (i + 1) ≤ Nat.fib i' := by
  intro i' hi'
  by_contra h
  have hle : i' ≤ i := by
    by_contra h'
    exact h (Nat.fib_mono (by omega))
  have := Nat.fib_mono hle
  omega

lemma fin (w v i k j : ℕ) (hk : k = i + 1) (hv : w = v) (h1 : Nat.fib i ≤ v)
    (h2 : v < Nat.fib k) (h3 : v + Nat.fib j = Nat.fib k) :
    ∃ i j : ℕ, w < Nat.fib i ∧ (∀ i' : ℕ, w < Nat.fib i' → Nat.fib i ≤ Nat.fib i') ∧
      w + Nat.fib j = Nat.fib i := by
  subst hv hk
  exact ⟨i + 1, j, h2, key w i h1, h3⟩

lemma T1 (n : ℕ) : T (n + 1) 1 = col (n + 1) + col n := by
  simp [T]

lemma T2 (n : ℕ) : T (n + 2) 2 = col (n + 2) + 2 * col (n + 1) + col n := by
  simp [T]
  ring

lemma T1e (m : ℕ) : T (2 * m + 2) 1 = Nat.fib (3 * m + 3) + Nat.fib (3 * m + 2) := by
  rw [show 2 * m + 2 = (2 * m + 1) + 1 by ring, T1, show 2 * m + 1 + 1 = 2 * m + 2 by ring,
    col_even, col_odd]

lemma T1o (m : ℕ) : T (2 * m + 3) 1 = Nat.fib (3 * m + 5) + Nat.fib (3 * m + 3) := by
  rw [show 2 * m + 3 = (2 * m + 2) + 1 by ring, T1, show 2 * m + 2 + 1 = 2 * (m + 1) + 1 by ring,
    col_odd, col_even, show 3 * (m + 1) + 2 = 3 * m + 5 by ring]

lemma T2e (m : ℕ) : T (2 * m + 4) 2 =
    Nat.fib (3 * m + 6) + 2 * Nat.fib (3 * m + 5) + Nat.fib (3 * m + 3) := by
  rw [show 2 * m + 4 = (2 * m + 2) + 2 by ring, T2, show 2 * m + 2 + 2 = 2 * (m + 1) + 2 by ring,
    show 2 * m + 2 + 1 = 2 * (m + 1) + 1 by ring, col_even, col_odd, col_even,
    show 3 * (m + 1) + 3 = 3 * m + 6 by ring, show 3 * (m + 1) + 2 = 3 * m + 5 by ring]

lemma T2o (m : ℕ) : T (2 * m + 3) 2 =
    Nat.fib (3 * m + 5) + 2 * Nat.fib (3 * m + 3) + Nat.fib (3 * m + 2) := by
  rw [show 2 * m + 3 = (2 * m + 1) + 2 by ring, T2, show 2 * m + 1 + 2 = 2 * (m + 1) + 1 by ring,
    show 2 * m + 1 + 1 = 2 * m + 2 by ring, col_odd, col_even, col_odd,
    show 3 * (m + 1) + 2 = 3 * m + 5 by ring]

lemma fibs (m : ℕ) :
    Nat.fib (3 * m + 2) = Nat.fib (3 * m) + Nat.fib (3 * m + 1) ∧
    Nat.fib (3 * m + 3) = Nat.fib (3 * m + 1) + Nat.fib (3 * m + 2) ∧
    Nat.fib (3 * m + 4) = Nat.fib (3 * m + 2) + Nat.fib (3 * m + 3) ∧
    Nat.fib (3 * m + 5) = Nat.fib (3 * m + 3) + Nat.fib (3 * m + 4) ∧
    Nat.fib (3 * m + 6) = Nat.fib (3 * m + 4) + Nat.fib (3 * m + 5) ∧
    Nat.fib (3 * m + 7) = Nat.fib (3 * m + 5) + Nat.fib (3 * m + 6) ∧
    Nat.fib (3 * m + 8) = Nat.fib (3 * m + 6) + Nat.fib (3 * m + 7) ∧
    0 < Nat.fib (3 * m + 1) :=
  ⟨Nat.fib_add_two, Nat.fib_add_two, Nat.fib_add_two, Nat.fib_add_two, Nat.fib_add_two,
    Nat.fib_add_two, Nat.fib_add_two, Nat.fib_pos.mpr (by omega)⟩

end OMA.A323013

open OMA.A323013 OMA.S_oeis_a323013 in
theorem OMA.solution : type_of% @OMA.S_oeis_a323013.main := by
  intro n k hk1 hk3 hkn
  interval_cases k
  · rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      have := fibs m
      exact fin _ _ (3 * m + 3) (3 * m + 4) (3 * m + 2) rfl (col_even m) (by omega) (by omega) (by omega)
    · have := fibs m
      exact fin _ _ (3 * m + 2) (3 * m + 3) (3 * m + 1) rfl (col_odd m) (by omega) (by omega) (by omega)
  · rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      have := fibs m
      exact fin _ _ (3 * m + 4) (3 * m + 5) (3 * m + 3) rfl (T1e m) (by omega) (by omega) (by omega)
    · obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      have := fibs m
      exact fin _ _ (3 * m + 5) (3 * m + 6) (3 * m + 2) rfl (T1o m) (by omega) (by omega) (by omega)
  · rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · obtain ⟨m, rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
      have := fibs m
      exact fin _ _ (3 * m + 7) (3 * m + 8) (3 * m + 2) rfl (T2e m) (by omega) (by omega) (by omega)
    · obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      have := fibs m
      exact fin _ _ (3 * m + 6) (3 * m + 7) (3 * m + 4) rfl (T2o m) (by omega) (by omega) (by omega)
