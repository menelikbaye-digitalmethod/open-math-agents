import OMAStatements.S_oeis_a298000
import Mathlib

-- Credit: ＠zanperko (Žan Perko), shorter proof

theorem OMA.solution : type_of% @OMA.S_oeis_a298000.main := by
  intro a b s v c d f o p q e n w
  have r : ∀ m, a (m+1+1) + b (m+1) = 2 * b (m+1+1) + 2*m+4 := fun m => by
    have h := e (m+1+1) (by omega)
    simp [d, f] at h
    omega
  have g : ∀ n, n + 3 ≤ b n := fun n => by simpa [o] using v.add_le_nat n 0
  have M : ∀ n, b n < b (n+1) := fun n => v n.lt_succ_self
  have K : ∀ n y J, b n < y → a J < y → y < a (J+1) → b (n+1) ≤ y := fun n y J h p q => by
    obtain ⟨k, rfl⟩ : y ∈ Set.range b := by
      by_contra h
      obtain ⟨i, rfl⟩ := (c y (by omega)).2 h
      have := @s.lt_iff_lt _ _ _ _ _ J i
      have := @s.lt_iff_lt _ _ _ _ _ i (J+1)
      omega
    exact v.monotone (v.lt_iff_lt.1 h)
  have t := r 0
  simp at t
  have S : ∀ n, ∃ j, b n = n+j+3 ∧ a (j+1) < b n ∧ b n < a (j+1+1) ∧
      ∀ k, n = k+1 → b n ≤ b k + 2 := by
    intro n
    induction' n using Nat.strong_induction_on with n I
    rcases n with _ | n
    · exact ⟨0, by omega, by simp; omega, by simp; omega, by simp⟩
    · obtain ⟨j, G, H, L, -⟩ := I n n.lt_succ_self
      have := M n
      by_cases F : b n + 1 = a (j+1+1)
      · have := r j
        have := r (j+1)
        have := g (j+1+1)
        have := M (j+1)
        have := M (j+1+1)
        obtain ⟨_, -, -, -, h⟩ := I (j+1+1) (by omega)
        have := h (j+1) rfl
        have := K n (b n + 2) (j+1+1) (by omega) (by omega) (by omega)
        have : b (n+1) ≠ a (j+1+1) := fun h => (c _ (by omega)).1 ⟨_, rfl⟩ ⟨_, h⟩
        exact ⟨j+1, by omega, by omega, by omega, fun k h => by cases h; omega⟩
      · have := K n (b n + 1) (j+1) (by omega) (by omega) (by omega)
        exact ⟨j, by omega, by omega, by omega, fun k h => by cases h; omega⟩
  have z := Real.sqrt_nonneg 2
  have x := Real.mul_self_sqrt zero_le_two
  have C : 1.414 ≤ √2 := by nlinarith
  have D : √2 ≤ 1.415 := by nlinarith
  have B : ∀ n, 1.15 ≤ a (n+1+1) - (2+√2)*(n+2) ∧ a (n+1+1) - (2+√2)*(n+2) ≤ 3.95 := by
    intro n
    induction' n using Nat.strong_induction_on with n I
    rcases n with _ | m
    · simp [show a 2 = 10 by omega]
      constructor <;> linarith
    · obtain ⟨j, G, H, L, N⟩ := S (m+1+1+1)
      have := N (m+1+1) rfl
      have := r (m+1)
      have := M (m+1+1)
      have E : j ≤ m := by
        rcases j with _ | q
        · omega
        · have := r q
          have := g (q+1+1)
          have := M (q+1)
          omega
      obtain ⟨O, P, Q, R⟩ : 3*m+13+j ≤ a (m+1+1+1) ∧ a (m+1+1+1) ≤ 3*m+14+j ∧
        a (j+1) + 1 ≤ m+j+6 ∧ m+j+7 ≤ a (j+1+1) := by omega
      rify at O P Q R
      have u := (I j (by omega)).2
      have q : √2*√2*j = 2*j := by rw [x]
      push_cast
      constructor
      · nlinarith
      · rcases j with _ | i
        · norm_num at P ⊢
          nlinarith
        · have l := (I i (by omega)).1
          push_cast at *
          nlinarith
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' w
  rcases k with _ | k
  · norm_num [f]
    linarith
  · have := (B k).2
    push_cast
    linarith
